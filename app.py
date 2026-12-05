"""FlockKeeper - poultry management (hardened edition).

Security model (short version):
  * CSRF token on every POST, strict CSP, no inline scripts/styles, no external assets
  * Passwords: scrypt hashes, 12+ chars, forced change of default/temporary passwords
  * Login throttling (per account and per IP) + constant-time-ish failure path
  * Server-side session invalidation on password change / account disable, 30 min idle timeout
  * Sensitive free-text fields (customer, descriptions, notes) encrypted at rest (Fernet / AES)
  * Append-only audit log, encrypted downloadable backups, DB file permissions 0600
  * Secrets never hard-coded: env vars in production, random key files for local use
"""
import hmac
import io
import os
import secrets
import sqlite3
import sys
import time
from contextlib import contextmanager
from datetime import date, datetime, timedelta
from functools import wraps

from cryptography.fernet import Fernet, InvalidToken
from flask import (Flask, abort, flash, g, redirect, render_template, request,
                   send_file, session, url_for)
from markupsafe import Markup
from werkzeug.middleware.proxy_fix import ProxyFix
from werkzeug.security import check_password_hash, generate_password_hash

APP_DIR = os.path.abspath(os.path.dirname(__file__))
DATABASE = os.environ.get("CHICKEN_DB", os.path.join(APP_DIR, "chicken_management.db"))
KEY_DIR = os.environ.get("KEY_DIR", os.path.join(os.path.dirname(DATABASE), "keys"))

CHICKEN_TYPES = ("layers", "broilers", "cockerels")
REMOVE_REASONS = ("died", "consumed", "culled", "correction")
MAX_LOGIN_FAILS_USER = 5
MAX_LOGIN_FAILS_IP = 25
LOCKOUT_SECONDS = 15 * 60
DEFAULT_PASSWORDS = ("ChangeMe123!",)


# ----------------------------------------------------------------- secrets / crypto
def _load_key(env_name, file_name, generator):
    value = os.environ.get(env_name)
    if value:
        return value.encode()
    os.makedirs(KEY_DIR, mode=0o700, exist_ok=True)
    path = os.path.join(KEY_DIR, file_name)
    if os.path.exists(path):
        with open(path, "rb") as fh:
            return fh.read().strip()
    key = generator()
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
    with os.fdopen(fd, "wb") as fh:
        fh.write(key)
    return key


SECRET_KEY = _load_key("SECRET_KEY", "secret.key", lambda: secrets.token_hex(32).encode())
DATA_KEY = _load_key("DATA_KEY", "data.key", Fernet.generate_key)
fernet = Fernet(DATA_KEY)


def enc(text):
    """Encrypt text for storage. Empty values stay empty."""
    if not text:
        return text
    return "enc:" + fernet.encrypt(text.encode()).decode()


def dec(text):
    """Decrypt a stored value; legacy plaintext passes straight through."""
    if text and text.startswith("enc:"):
        try:
            return fernet.decrypt(text[4:].encode()).decode()
        except InvalidToken:
            return "[unreadable - wrong key]"
    return text


# ----------------------------------------------------------------- app
app = Flask(__name__)
if os.environ.get("TRUST_PROXY") == "1":  # set on Render/Heroku so client IPs & HTTPS are seen correctly
    app.wsgi_app = ProxyFix(app.wsgi_app, x_for=1, x_proto=1, x_host=1)

COOKIE_SECURE = os.environ.get("COOKIE_SECURE", "1") != "0"
app.config.update(
    SECRET_KEY=SECRET_KEY,
    SESSION_COOKIE_HTTPONLY=True,
    SESSION_COOKIE_SAMESITE="Strict",
    SESSION_COOKIE_SECURE=COOKIE_SECURE,
    SESSION_COOKIE_NAME="__Host-fk" if COOKIE_SECURE else "fk",
    PERMANENT_SESSION_LIFETIME=timedelta(minutes=30),
    MAX_CONTENT_LENGTH=64 * 1024,
)


def now():
    return datetime.now().astimezone().isoformat(timespec="seconds")


# ----------------------------------------------------------------- database
def get_db():
    if "db" not in g:
        g.db = sqlite3.connect(DATABASE, timeout=10, isolation_level=None)  # explicit transactions
        g.db.row_factory = sqlite3.Row
        g.db.execute("PRAGMA foreign_keys = ON")
        g.db.execute("PRAGMA busy_timeout = 10000")
    return g.db


@app.teardown_appcontext
def close_db(error=None):
    db = g.pop("db", None)
    if db is not None:
        db.close()


@contextmanager
def tx(db):
    """Atomic write block. BEGIN IMMEDIATE takes the write lock up-front so two
    simultaneous sales can never both pass the stock check."""
    db.execute("BEGIN IMMEDIATE")
    try:
        yield db
        db.execute("COMMIT")
    except Exception:
        db.execute("ROLLBACK")
        raise


def _columns(db, table):
    return {r["name"] for r in db.execute(f"PRAGMA table_info({table})")}


def init_db():
    db = sqlite3.connect(DATABASE, isolation_level=None)
    db.row_factory = sqlite3.Row
    db.execute("PRAGMA journal_mode = WAL")
    db.executescript("""
    CREATE TABLE IF NOT EXISTS users (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        username TEXT UNIQUE NOT NULL,
        password_hash TEXT NOT NULL,
        role TEXT NOT NULL DEFAULT 'user',
        created_at TEXT NOT NULL
    );
    CREATE TABLE IF NOT EXISTS stock (
        chicken_type TEXT PRIMARY KEY,
        quantity INTEGER NOT NULL DEFAULT 0 CHECK(quantity >= 0)
    );
    CREATE TABLE IF NOT EXISTS transactions (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        kind TEXT NOT NULL CHECK(kind IN ('sale','expense')),
        name TEXT NOT NULL,
        amount REAL NOT NULL CHECK(amount >= 0),
        created_at TEXT NOT NULL
    );
    CREATE TABLE IF NOT EXISTS stock_movements (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        chicken_type TEXT NOT NULL,
        delta INTEGER NOT NULL,
        reason TEXT NOT NULL,
        ref_transaction INTEGER,
        username TEXT,
        created_at TEXT NOT NULL
    );
    CREATE TABLE IF NOT EXISTS vaccinations (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        chicken_type TEXT NOT NULL,
        vaccine TEXT NOT NULL,
        due_date TEXT NOT NULL,
        status TEXT NOT NULL DEFAULT 'pending' CHECK(status IN ('pending','done')),
        done_date TEXT,
        notes TEXT,
        created_at TEXT NOT NULL
    );
    CREATE TABLE IF NOT EXISTS login_attempts (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        username TEXT NOT NULL,
        ip TEXT NOT NULL,
        ts INTEGER NOT NULL
    );
    CREATE TABLE IF NOT EXISTS audit_log (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        username TEXT,
        action TEXT NOT NULL,
        detail TEXT,
        ip TEXT,
        created_at TEXT NOT NULL
    );
    """)
    # --- additive migrations (safe on an existing database) ---
    for col, ddl in {
        "active": "INTEGER NOT NULL DEFAULT 1",
        "session_version": "INTEGER NOT NULL DEFAULT 1",
        "must_change_password": "INTEGER NOT NULL DEFAULT 0",
    }.items():
        if col not in _columns(db, "users"):
            db.execute(f"ALTER TABLE users ADD COLUMN {col} {ddl}")
    for col, ddl in {
        "chicken_type": "TEXT", "quantity": "INTEGER", "unit_price": "REAL",
        "customer": "TEXT", "voided": "INTEGER NOT NULL DEFAULT 0", "created_by": "TEXT",
    }.items():
        if col not in _columns(db, "transactions"):
            db.execute(f"ALTER TABLE transactions ADD COLUMN {col} {ddl}")
    for kind in CHICKEN_TYPES:
        db.execute("INSERT OR IGNORE INTO stock(chicken_type, quantity) VALUES (?, 0)", (kind,))

    # Any account still using a known default password must change it at next login.
    for u in db.execute("SELECT id, password_hash FROM users").fetchall():
        if any(check_password_hash(u["password_hash"], d) for d in DEFAULT_PASSWORDS):
            db.execute("UPDATE users SET must_change_password=1 WHERE id=?", (u["id"],))

    if db.execute("SELECT COUNT(*) FROM users").fetchone()[0] == 0:
        initial = os.environ.get("ADMIN_PASSWORD")
        generated = False
        if not initial or password_problem(initial, "admin"):
            initial, generated = secrets.token_urlsafe(14), True
        db.execute("INSERT INTO users(username,password_hash,role,created_at,must_change_password) VALUES (?,?,?,?,?)",
                   ("admin", generate_password_hash(initial), "admin", now(), 1 if generated else 0))
        if generated:
            print("\n  *** First run: admin account created ***\n"
                  f"  username: admin\n  password: {initial}\n"
                  "  (shown once - you will be asked to change it at first login)\n", file=sys.stderr)
    db.close()
    try:
        os.chmod(DATABASE, 0o600)
    except OSError:
        pass


# ----------------------------------------------------------------- security helpers
COMMON_PASSWORDS = {"password", "password123", "123456789012", "qwertyuiop12", "changeme123!", "admin1234567",
                    "chickenfarm1", "letmein12345"}


def password_problem(password, username=""):
    if len(password) < 12:
        return "Password must be at least 12 characters."
    if not any(c.isalpha() for c in password) or not any(c.isdigit() for c in password):
        return "Password must contain both letters and numbers."
    if password.lower() in COMMON_PASSWORDS or (username and username.lower() in password.lower()):
        return "Password is too easy to guess."
    return None


def client_ip():
    return request.remote_addr or "unknown"


def audit(action, detail="", username=None):
    if username is None:
        u = getattr(g, "user", None)
        username = u["username"] if u else None
    get_db().execute("INSERT INTO audit_log(username,action,detail,ip,created_at) VALUES (?,?,?,?,?)",
                     (username, action, detail[:300], client_ip(), now()))


def locked_out(db, username):
    cutoff = int(time.time()) - LOCKOUT_SECONDS
    db.execute("DELETE FROM login_attempts WHERE ts < ?", (cutoff,))
    by_user = db.execute("SELECT COUNT(*) FROM login_attempts WHERE username=? AND ts>=?",
                         (username.lower(), cutoff)).fetchone()[0]
    by_ip = db.execute("SELECT COUNT(*) FROM login_attempts WHERE ip=? AND ts>=?",
                       (client_ip(), cutoff)).fetchone()[0]
    return by_user >= MAX_LOGIN_FAILS_USER or by_ip >= MAX_LOGIN_FAILS_IP


_DUMMY_HASH = generate_password_hash("not-a-real-password")


def csrf_token():
    if "_csrf" not in session:
        session["_csrf"] = secrets.token_hex(32)
    return session["_csrf"]


app.jinja_env.globals["csrf_input"] = lambda: Markup(
    f'<input type="hidden" name="_csrf" value="{csrf_token()}">')


@app.before_request
def security_gate():
    g.user = None
    if request.method == "POST":
        sent = request.form.get("_csrf", "")
        if not hmac.compare_digest(sent, session.get("_csrf", "x")):
            abort(400, "Security token missing or expired. Go back, refresh the page and try again.")
    if "user_id" in session:
        row = get_db().execute(
            "SELECT id, username, role, active, session_version, must_change_password FROM users WHERE id=?",
            (session["user_id"],)).fetchone()
        if row and row["active"] and row["session_version"] == session.get("sv"):
            g.user = row
            session.permanent = True
        else:
            session.clear()
    if (g.user and g.user["must_change_password"]
            and request.endpoint not in ("settings", "logout", "static")):
        flash("For your security, set a new password before continuing.", "error")
        return redirect(url_for("settings"))


@app.after_request
def secure_headers(resp):
    resp.headers["Content-Security-Policy"] = (
        "default-src 'none'; style-src 'self'; img-src 'self' data:; font-src 'self'; "
        "form-action 'self'; base-uri 'none'; frame-ancestors 'none'")
    resp.headers["X-Content-Type-Options"] = "nosniff"
    resp.headers["X-Frame-Options"] = "DENY"
    resp.headers["Referrer-Policy"] = "no-referrer"
    resp.headers["Permissions-Policy"] = "camera=(), microphone=(), geolocation=(), payment=()"
    resp.headers["Cross-Origin-Opener-Policy"] = "same-origin"
    if COOKIE_SECURE:
        resp.headers["Strict-Transport-Security"] = "max-age=31536000; includeSubDomains"
    if request.endpoint != "static":
        resp.headers["Cache-Control"] = "no-store"
    return resp


@app.errorhandler(400)
def bad_request(e):
    return render_template("error.html", code=400, message=e.description), 400


@app.errorhandler(404)
def not_found(e):
    return render_template("error.html", code=404, message="That page does not exist."), 404


@app.errorhandler(413)
def too_large(e):
    return render_template("error.html", code=413, message="Request too large."), 413


@app.errorhandler(500)
def server_error(e):
    return render_template("error.html", code=500, message="Something went wrong. Nothing was saved."), 500


def login_required(view):
    @wraps(view)
    def wrapped(*a, **kw):
        if not g.user:
            return redirect(url_for("login"))
        return view(*a, **kw)
    return wrapped


def admin_required(view):
    @wraps(view)
    def wrapped(*a, **kw):
        if not g.user:
            return redirect(url_for("login"))
        if g.user["role"] != "admin":
            flash("Administrator access is required.", "error")
            return redirect(url_for("dashboard"))
        return view(*a, **kw)
    return wrapped


@app.context_processor
def inject_globals():
    return {"logged_in_user": g.get("user"), "today": date.today().isoformat()}


@app.template_filter("ugx")
def ugx_filter(v):
    return f"UGX {float(v or 0):,.0f}"


@app.template_filter("num")
def num_filter(v):
    return f"{int(v or 0):,}"


@app.template_filter("dec")
def dec_filter(v):
    return dec(v) or ""


@app.template_filter("day")
def day_filter(v):
    return (v or "")[:10]


@app.template_filter("clock")
def clock_filter(v):
    return (v or "")[:16].replace("T", " ")


# ----------------------------------------------------------------- analytics / chart
def _nice_step(span, ticks=4):
    raw = span / ticks if span else 1
    mag = 10 ** (len(str(int(raw))) - 1) if raw >= 1 else 1
    for m in (1, 2, 2.5, 5, 10):
        if raw <= m * mag:
            return m * mag
    return 10 * mag


def _short(v):
    a = abs(v)
    if a >= 1_000_000:
        s = f"{v / 1_000_000:.1f}".rstrip("0").rstrip(".") + "M"
    elif a >= 1_000:
        s = f"{v / 1_000:.0f}k"
    else:
        s = f"{v:.0f}"
    return s


def series_for(db, rng):
    today = date.today()
    if rng == "30d":
        keys = [(today - timedelta(days=i)).isoformat() for i in range(29, -1, -1)]
        labels = [k[8:] for k in keys]
        width = 10
    else:
        n = 12 if rng == "12m" else 6
        keys, y, m = [], today.year, today.month
        for _ in range(n):
            keys.append(f"{y:04d}-{m:02d}")
            m -= 1
            if m == 0:
                y, m = y - 1, 12
        keys.reverse()
        names = ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"]
        labels = [names[int(k[5:7]) - 1] for k in keys]
        width = len(keys[0])
    sales = dict.fromkeys(keys, 0.0)
    expenses = dict.fromkeys(keys, 0.0)
    for r in db.execute("SELECT substr(created_at,1,?) k, kind, SUM(amount) s FROM transactions "
                        "WHERE voided=0 AND substr(created_at,1,?) >= ? GROUP BY k, kind",
                        (width, width, keys[0])):
        (sales if r["kind"] == "sale" else expenses)[r["k"]] = r["s"]
    return keys, labels, [sales[k] for k in keys], [expenses[k] for k in keys]


def build_chart(db, metric="both", rng="6m"):
    keys, labels, sales, expenses = series_for(db, rng)
    profit = [s - e for s, e in zip(sales, expenses)]
    series = []
    if metric in ("sales", "both"):
        series.append(("sales", "Sales", sales))
    if metric in ("profit", "both"):
        series.append(("profit", "Profit", profit))
    W, H, L, R, T, B = 760, 320, 58, 14, 18, 38
    vals = [v for _, _, s in series for v in s]
    lo, hi = min(0, min(vals)), max(0, max(vals))
    if hi == lo:
        hi = 1000
    step = _nice_step(hi - lo)
    top = step * -(-hi // step) if hi > 0 else 0
    bottom = step * -(-abs(lo) // step) * -1 if lo < 0 else 0
    span = (top - bottom) or step

    def y(v):
        return T + (top - v) / span * (H - T - B)

    n, k = len(keys), len(series)
    slot = (W - L - R) / n
    bw = max(2, min(34, slot * 0.72 / k))
    out = [f'<svg class="chart" viewBox="0 0 {W} {H}" role="img" '
           f'aria-label="{", ".join(s[1] for s in series)} by period">']
    t = bottom
    while t <= top + 1e-9:
        out.append(f'<line class="grid" x1="{L}" x2="{W - R}" y1="{y(t):.1f}" y2="{y(t):.1f}"/>')
        out.append(f'<text class="axis" x="{L - 8}" y="{y(t) + 4:.1f}" text-anchor="end">{_short(t)}</text>')
        t += step
    out.append(f'<line class="baseline" x1="{L}" x2="{W - R}" y1="{y(0):.1f}" y2="{y(0):.1f}"/>')
    every = 3 if n > 20 else 1
    for i, key in enumerate(keys):
        cx = L + slot * i + slot / 2
        if i % every == 0:
            out.append(f'<text class="axis" x="{cx:.1f}" y="{H - 14}" text-anchor="middle">{labels[i]}</text>')
        for j, (cls, name, vals_) in enumerate(series):
            v = vals_[i]
            x = cx - (bw * k) / 2 + j * bw
            y0, y1 = y(0), y(v)
            h = max(abs(y1 - y0), 0)
            if h < 0.5:
                continue
            out.append(f'<rect class="bar {cls}" x="{x:.1f}" y="{min(y0, y1):.1f}" width="{bw - 1.5:.1f}" '
                       f'height="{h:.1f}" rx="2"><title>{labels[i]} {key[:4] if rng != "30d" else key[:7]} - '
                       f'{name}: UGX {v:,.0f}</title></rect>')
    if not any(vals):
        out.append(f'<text class="empty" x="{W / 2}" y="{H / 2 - 6}" text-anchor="middle">'
                   'No sales recorded in this period yet</text>')
    out.append("</svg>")
    return {"svg": Markup("".join(out)), "series": series,
            "total_sales": sum(sales), "total_profit": sum(profit), "total_expenses": sum(expenses)}


def chart_args():
    metric = request.args.get("metric", "both")
    rng = request.args.get("range", "6m")
    return (metric if metric in ("sales", "profit", "both") else "both",
            rng if rng in ("30d", "6m", "12m") else "6m")


# ----------------------------------------------------------------- auth routes
@app.route("/")
def index():
    return redirect(url_for("dashboard") if g.user else url_for("login"))


@app.route("/login", methods=["GET", "POST"])
def login():
    if request.method == "POST":
        db = get_db()
        username = request.form.get("username", "").strip()[:64]
        password = request.form.get("password", "")[:256]
        if locked_out(db, username):
            audit("login_locked", username, username=username)
            flash("Too many failed attempts. Try again in 15 minutes.", "error")
            return render_template("login.html"), 429
        user = db.execute("SELECT * FROM users WHERE username=?", (username,)).fetchone()
        ok = check_password_hash(user["password_hash"] if user else _DUMMY_HASH, password)
        if user and ok and user["active"]:
            session.clear()
            session["user_id"] = user["id"]
            session["sv"] = user["session_version"]
            session.permanent = True
            db.execute("DELETE FROM login_attempts WHERE username=?", (username.lower(),))
            g.user = user
            audit("login", "success")
            return redirect(url_for("dashboard"))
        db.execute("INSERT INTO login_attempts(username,ip,ts) VALUES (?,?,?)",
                   (username.lower(), client_ip(), int(time.time())))
        audit("login_failed", username, username=username)
        flash("Invalid username or password.", "error")  # never reveal which part was wrong
    return render_template("login.html")


@app.route("/logout", methods=["POST"])
def logout():
    if g.user:
        audit("logout")
    session.clear()
    flash("You have been logged out.", "success")
    return redirect(url_for("login"))


# ----------------------------------------------------------------- dashboard
@app.route("/dashboard")
@login_required
def dashboard():
    db = get_db()
    stock_rows = db.execute("SELECT chicken_type, quantity FROM stock ORDER BY chicken_type").fetchall()
    sales = db.execute("SELECT COALESCE(SUM(amount),0) FROM transactions WHERE kind='sale' AND voided=0").fetchone()[0]
    expenses = db.execute("SELECT COALESCE(SUM(amount),0) FROM transactions WHERE kind='expense' AND voided=0").fetchone()[0]
    recent = db.execute("SELECT * FROM transactions WHERE voided=0 ORDER BY id DESC LIMIT 6").fetchall()
    due = db.execute("SELECT * FROM vaccinations WHERE status='pending' AND due_date <= ? ORDER BY due_date",
                     ((date.today() + timedelta(days=7)).isoformat(),)).fetchall()
    metric, rng = chart_args()
    return render_template("dashboard.html", stock=stock_rows, sales=sales, expenses=expenses,
                           profit=sales - expenses, recent=recent, due=due,
                           total_birds=sum(r["quantity"] for r in stock_rows),
                           chart=build_chart(db, metric, rng), metric=metric, rng=rng)


# ----------------------------------------------------------------- stock
@app.route("/stock", methods=["GET", "POST"])
@login_required
def stock():
    db = get_db()
    if request.method == "POST":
        kind = request.form.get("chicken_type", "").lower()
        action = request.form.get("action", "add")
        reason = request.form.get("reason", "correction")
        try:
            quantity = int(request.form.get("quantity", ""))
            if kind not in CHICKEN_TYPES or quantity <= 0 or quantity > 1_000_000 or action not in ("add", "remove"):
                raise ValueError
            if action == "remove" and reason not in REMOVE_REASONS:
                raise ValueError
            with tx(db):
                row = db.execute("SELECT quantity FROM stock WHERE chicken_type=?", (kind,)).fetchone()
                delta = quantity if action == "add" else -quantity
                if row["quantity"] + delta < 0:
                    raise OverflowError
                db.execute("UPDATE stock SET quantity=quantity+? WHERE chicken_type=?", (delta, kind))
                db.execute("INSERT INTO stock_movements(chicken_type,delta,reason,username,created_at) VALUES (?,?,?,?,?)",
                           (kind, delta, "added" if action == "add" else reason, g.user["username"], now()))
                audit("stock_" + action, f"{kind} {delta:+d}")
            flash("Stock updated.", "success")
            return redirect(url_for("stock"))
        except OverflowError:
            flash("There is not enough stock to remove that quantity.", "error")
        except (ValueError, TypeError):
            flash("Choose a chicken type, a reason and a quantity greater than zero.", "error")
    rows = db.execute("SELECT chicken_type, quantity FROM stock ORDER BY chicken_type").fetchall()
    moves = db.execute("SELECT * FROM stock_movements ORDER BY id DESC LIMIT 15").fetchall()
    return render_template("stock.html", stock=rows, chicken_types=CHICKEN_TYPES,
                           reasons=REMOVE_REASONS, moves=moves)


# ----------------------------------------------------------------- sales & expenses
@app.route("/transactions", methods=["GET", "POST"])
@login_required
def transactions():
    db = get_db()
    if request.method == "POST":
        kind = request.form.get("kind", "")
        try:
            if kind == "sale":
                ctype = request.form.get("chicken_type", "").lower()
                qty = int(request.form.get("quantity", ""))
                price = float(request.form.get("unit_price", ""))
                customer = request.form.get("customer", "").strip()[:80]
                if ctype not in CHICKEN_TYPES or qty <= 0 or qty > 1_000_000 or not (0 <= price <= 1e9):
                    raise ValueError
                with tx(db):  # the sale and the stock reduction succeed or fail together
                    row = db.execute("SELECT quantity FROM stock WHERE chicken_type=?", (ctype,)).fetchone()
                    if row["quantity"] < qty:
                        raise OverflowError(f"Only {row['quantity']:,} {ctype} in stock.")
                    total = round(qty * price, 2)
                    cur = db.execute(
                        "INSERT INTO transactions(kind,name,amount,created_at,chicken_type,quantity,unit_price,customer,created_by) "
                        "VALUES ('sale',?,?,?,?,?,?,?,?)",
                        (enc(f"{qty} {ctype} sold"), total, now(), ctype, qty, price, enc(customer), g.user["username"]))
                    db.execute("UPDATE stock SET quantity=quantity-? WHERE chicken_type=?", (qty, ctype))
                    db.execute("INSERT INTO stock_movements(chicken_type,delta,reason,ref_transaction,username,created_at) "
                               "VALUES (?,?,?,?,?,?)", (ctype, -qty, "sold", cur.lastrowid, g.user["username"], now()))
                    audit("sale", f"#{cur.lastrowid} {qty} {ctype} = {total:,.0f}")
                flash(f"Sale recorded. {qty:,} {ctype} removed from stock.", "success")
            elif kind == "expense":
                name = request.form.get("name", "").strip()[:120]
                amount = float(request.form.get("amount", ""))
                if not name or not (0 <= amount <= 1e9):
                    raise ValueError
                with tx(db):
                    cur = db.execute("INSERT INTO transactions(kind,name,amount,created_at,created_by) "
                                     "VALUES ('expense',?,?,?,?)", (enc(name), amount, now(), g.user["username"]))
                    audit("expense", f"#{cur.lastrowid} {amount:,.0f}")
                flash("Expense recorded.", "success")
            else:
                raise ValueError
            return redirect(url_for("transactions"))
        except OverflowError as e:
            flash(str(e) + " Add stock first or lower the quantity.", "error")
        except (ValueError, TypeError):
            flash("Check the form: choose a type, then enter a positive quantity and a valid price/amount.", "error")
    rows = db.execute("SELECT * FROM transactions ORDER BY id DESC LIMIT 200").fetchall()
    stock_rows = db.execute("SELECT chicken_type, quantity FROM stock ORDER BY chicken_type").fetchall()
    return render_template("transactions.html", transactions=rows, stock=stock_rows, chicken_types=CHICKEN_TYPES)


@app.route("/transactions/<int:transaction_id>/void", methods=["POST"])
@admin_required
def void_transaction(transaction_id):
    """Records are never deleted (audit trail). Voiding a sale puts the birds back in stock."""
    db = get_db()
    with tx(db):
        t = db.execute("SELECT * FROM transactions WHERE id=? AND voided=0", (transaction_id,)).fetchone()
        if not t:
            flash("Transaction not found or already voided.", "error")
            return redirect(url_for("transactions"))
        db.execute("UPDATE transactions SET voided=1 WHERE id=?", (transaction_id,))
        if t["kind"] == "sale" and t["chicken_type"] and t["quantity"]:
            db.execute("UPDATE stock SET quantity=quantity+? WHERE chicken_type=?", (t["quantity"], t["chicken_type"]))
            db.execute("INSERT INTO stock_movements(chicken_type,delta,reason,ref_transaction,username,created_at) "
                       "VALUES (?,?,?,?,?,?)", (t["chicken_type"], t["quantity"], "sale voided", t["id"],
                                                g.user["username"], now()))
        audit("void", f"#{transaction_id} {t['kind']} {t['amount']:,.0f}")
    flash("Transaction voided" + (" and birds returned to stock." if t["kind"] == "sale" and t["quantity"] else "."), "success")
    return redirect(url_for("transactions"))


# ----------------------------------------------------------------- vaccination plan
# General guide only - confirm products and timing with your veterinarian / local programme.
SCHEDULES = {
    "layers": [(1, "Marek's disease"), (7, "Newcastle (Hitchner B1) + IB"), (14, "Gumboro (IBD)"),
               (21, "Newcastle (LaSota) booster"), (28, "Gumboro booster"), (42, "Fowl pox"),
               (56, "Fowl typhoid"), (112, "Newcastle + IB pre-lay booster")],
    "broilers": [(1, "Marek's disease"), (7, "Newcastle (Hitchner B1) + IB"), (14, "Gumboro (IBD)"),
                 (21, "Newcastle (LaSota) booster")],
    "cockerels": [(1, "Marek's disease"), (7, "Newcastle (Hitchner B1) + IB"), (14, "Gumboro (IBD)"),
                  (21, "Newcastle (LaSota) booster"), (28, "Gumboro booster"), (42, "Fowl pox")],
}


@app.route("/vaccination", methods=["GET", "POST"])
@login_required
def vaccination():
    db = get_db()
    if request.method == "POST":
        ctype = request.form.get("chicken_type", "").lower()
        try:
            if ctype not in CHICKEN_TYPES:
                raise ValueError
            if request.form.get("mode") == "schedule":
                start = date.fromisoformat(request.form.get("start_date", ""))
                with tx(db):
                    for offset, vaccine in SCHEDULES[ctype]:
                        db.execute("INSERT INTO vaccinations(chicken_type,vaccine,due_date,created_at) VALUES (?,?,?,?)",
                                   (ctype, vaccine, (start + timedelta(days=offset - 1)).isoformat(), now()))
                    audit("vaccination_plan", f"{ctype} from {start}")
                flash(f"Standard {ctype} schedule added.", "success")
            else:
                vaccine = request.form.get("vaccine", "").strip()[:100]
                due = date.fromisoformat(request.form.get("due_date", ""))
                if not vaccine:
                    raise ValueError
                with tx(db):
                    db.execute("INSERT INTO vaccinations(chicken_type,vaccine,due_date,notes,created_at) VALUES (?,?,?,?,?)",
                               (ctype, vaccine, due.isoformat(), enc(request.form.get("notes", "").strip()[:200]), now()))
                    audit("vaccination_add", f"{ctype} {vaccine}")
                flash("Vaccination added to the plan.", "success")
            return redirect(url_for("vaccination"))
        except (ValueError, TypeError):
            flash("Choose a chicken type, a vaccine name and a valid date.", "error")
    rows = db.execute("SELECT * FROM vaccinations ORDER BY status='done', due_date").fetchall()
    metric, rng = chart_args()
    return render_template("vaccination.html", rows=rows, chicken_types=CHICKEN_TYPES,
                           chart=build_chart(db, metric, rng), metric=metric, rng=rng,
                           today_iso=date.today().isoformat())


@app.route("/vaccination/<int:vid>/done", methods=["POST"])
@login_required
def vaccination_done(vid):
    db = get_db()
    with tx(db):
        db.execute("UPDATE vaccinations SET status='done', done_date=? WHERE id=?", (date.today().isoformat(), vid))
        audit("vaccination_done", f"#{vid}")
    flash("Marked as vaccinated.", "success")
    return redirect(url_for("vaccination"))


@app.route("/vaccination/<int:vid>/delete", methods=["POST"])
@admin_required
def vaccination_delete(vid):
    db = get_db()
    with tx(db):
        db.execute("DELETE FROM vaccinations WHERE id=?", (vid,))
        audit("vaccination_delete", f"#{vid}")
    flash("Vaccination removed.", "success")
    return redirect(url_for("vaccination"))


# ----------------------------------------------------------------- account
@app.route("/settings", methods=["GET", "POST"])
@login_required
def settings():
    user = g.user
    if request.method == "POST":
        db = get_db()
        old_password = request.form.get("old_password", "")
        new_username = request.form.get("new_username", "").strip()[:64] or user["username"]
        new_password = request.form.get("new_password", "")
        row = db.execute("SELECT * FROM users WHERE id=?", (user["id"],)).fetchone()
        problem = password_problem(new_password, new_username) if new_password else None
        if not check_password_hash(row["password_hash"], old_password):
            audit("password_change_failed")
            flash("Current password is incorrect.", "error")
        elif user["must_change_password"] and not new_password:
            flash("You must choose a new password.", "error")
        elif new_password and new_password == old_password:
            flash("The new password must be different from the current one.", "error")
        elif problem:
            flash(problem, "error")
        else:
            try:
                with tx(db):
                    if new_password:
                        db.execute("UPDATE users SET username=?, password_hash=?, session_version=session_version+1, "
                                   "must_change_password=0 WHERE id=?",
                                   (new_username, generate_password_hash(new_password), user["id"]))
                    else:
                        db.execute("UPDATE users SET username=? WHERE id=?", (new_username, user["id"]))
                    audit("account_update", "password changed" if new_password else "username changed")
                if new_password:  # all other sessions for this user are now invalid; keep this one
                    session["sv"] = db.execute("SELECT session_version FROM users WHERE id=?", (user["id"],)).fetchone()[0]
                flash("Account updated.", "success")
                return redirect(url_for("settings"))
            except sqlite3.IntegrityError:
                flash("That username is already taken.", "error")
    return render_template("settings.html", user=user)


# ----------------------------------------------------------------- admin
def _admin_count(db):
    return db.execute("SELECT COUNT(*) FROM users WHERE role='admin' AND active=1").fetchone()[0]


@app.route("/users", methods=["GET", "POST"])
@admin_required
def users():
    db = get_db()
    if request.method == "POST":
        username = request.form.get("username", "").strip()[:64]
        password = request.form.get("password", "")
        role = request.form.get("role", "user")
        problem = password_problem(password, username)
        if not username or problem or role not in ("admin", "user"):
            flash(problem or "Provide a username and a valid role.", "error")
        else:
            try:
                with tx(db):
                    db.execute("INSERT INTO users(username,password_hash,role,created_at,must_change_password) "
                               "VALUES (?,?,?,?,1)", (username, generate_password_hash(password), role, now()))
                    audit("user_create", f"{username} ({role})")
                flash("User created. They must set their own password at first login.", "success")
                return redirect(url_for("users"))
            except sqlite3.IntegrityError:
                flash("That username already exists.", "error")
    rows = db.execute("SELECT id,username,role,active,created_at FROM users ORDER BY id").fetchall()
    log = db.execute("SELECT * FROM audit_log ORDER BY id DESC LIMIT 25").fetchall()
    return render_template("users.html", users=rows, log=log)


@app.route("/users/<int:uid>/toggle", methods=["POST"])
@admin_required
def user_toggle(uid):
    db = get_db()
    with tx(db):
        u = db.execute("SELECT * FROM users WHERE id=?", (uid,)).fetchone()
        if not u:
            abort(404)
        if u["id"] == g.user["id"]:
            flash("You cannot disable your own account.", "error")
        elif u["active"] and u["role"] == "admin" and _admin_count(db) <= 1:
            flash("You cannot disable the last administrator.", "error")
        else:
            db.execute("UPDATE users SET active=?, session_version=session_version+1 WHERE id=?",
                       (0 if u["active"] else 1, uid))
            audit("user_disable" if u["active"] else "user_enable", u["username"])
            flash("Account " + ("disabled." if u["active"] else "enabled."), "success")
    return redirect(url_for("users"))


@app.route("/backup", methods=["POST"])
@admin_required
def backup():
    """Encrypted snapshot of the whole database (safe to store off-site)."""
    mem = sqlite3.connect(":memory:")
    src = sqlite3.connect(DATABASE)
    src.backup(mem)
    src.close()
    blob = mem.serialize()
    mem.close()
    token = fernet.encrypt(bytes(blob))
    audit("backup", f"{len(token):,} bytes")
    name = f"flockkeeper-{datetime.now():%Y%m%d-%H%M}.fkbak"
    return send_file(io.BytesIO(token), as_attachment=True, download_name=name, mimetype="application/octet-stream")


def _decrypt_backup(path, out):
    with open(path, "rb") as fh:
        data = fernet.decrypt(fh.read())
    fd = os.open(out, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
    with os.fdopen(fd, "wb") as fh:
        fh.write(data)
    print(f"Decrypted backup written to {out}")


init_db()  # runs on import too, so waitress/gunicorn get a ready database

if __name__ == "__main__":
    if len(sys.argv) == 4 and sys.argv[1] == "decrypt-backup":
        _decrypt_backup(sys.argv[2], sys.argv[3])
    else:
        app.run(debug=False, host="127.0.0.1", port=int(os.environ.get("PORT", "5000")))
