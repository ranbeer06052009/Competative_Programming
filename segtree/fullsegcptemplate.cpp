#pragma GCC optimize("Ofast,unroll-loops")
#include <bits/allocator.h>
#pragma GCC target("avx2")
#include <bits/stdc++.h>
using namespace std;
#define fastio() ios_base::sync_with_stdio(false); cin.tie(NULL);cout.tie(NULL)
// Captain levi Ackerman:
 /*"The only thing we're allowed to do is believe that we won't regret the choice we made."
 "The world doesn’t care about your pain — only your will to rise again."
 " Sometimme to find the way you must loose yourself in the grind"
 " No matter what kind of wisdom dictates the option you should pick No one will be able to tell if it's right or wrong until you arrive at some sort of outcome"*/

// Eren yeager:
/*"If you win, you live. If you lose, you die. If you don't fight, you can't win! So Fight ! Just Fight!"
"You'll Never Know. If You're Not The One Who's Continuing To Take That Path... Unless You Keep Moving Forward."*/

// Commander Erwin Smith :
/*"If you begin to regret, you’ll dull your future decisions and let others make your choices for you. Nobody can foretell the outcome. Each decision you make holds meaning only by affecting your next decision."*/


/* ---------------- pbds (order statistics tree) ---------------- */
#include <ext/pb_ds/assoc_container.hpp>
#include <ext/pb_ds/tree_policy.hpp>
using namespace __gnu_pbds;

template <class T, class Cmp = std::less<T>>
using ordered_set =
    tree<T, null_type, Cmp, rb_tree_tag, tree_order_statistics_node_update>;

template <class T, class Cmp = std::less_equal<T>>
using ordered_multiset =
    tree<T, null_type, Cmp, rb_tree_tag, tree_order_statistics_node_update>;

/* ---------------- aliases ---------------- */
using ll = long long;
using ull = unsigned long long;
using ld = long double;
using pii = pair<int, int>;
using pll = pair<ll, ll>;
using vi = vector<int>;
using vll = vector<ll>;
using vvi = vector<vi>;
using vvll = vector<vll>;
using vs = vector<string>;
using vpii = vector<pii>;
using vpll = vector<pll>;
using mii = map<int, int>;
using mll = map<ll, ll>;

constexpr ll MOD = 998244353;

/* ---------------- handy macros & helpers ---------------- */
#define all(x) begin(x), end(x)
#define rall(x) rbegin(x), rend(x)
#define ls(u) (u << 1)
#define rs(u) (u << 1 | 1)
#define rep(i, a, b) for (ll i = a; i <= b; i++)
#define rrep(i, a, b) for (ll i = a; i >= b; i--)
#define F first
#define S second

/* ---------------- Number Theory ---------------- */
const int MAX = 200005;
ll fact[MAX], invFact[MAX];

ll power(ll base, ll exp) {
    ll res = 1;
    base %= MOD;
    while (exp > 0) {
        if (exp % 2 == 1) res = (res * base) % MOD;
        base = (base * base) % MOD;
        exp /= 2;
    }
    return res;
}

ll modInverse(ll n) {
    return power(n, MOD - 2);
}

// Precomputes factorials in O(N)
void precompute() {
    fact[0] = 1;
    invFact[0] = 1;
    for (int i = 1; i < MAX; i++) {
        fact[i] = (fact[i - 1] * i) % MOD;
    }
    invFact[MAX - 1] = modInverse(fact[MAX - 1]);
    for (int i = MAX - 2; i >= 1; i--) {
        invFact[i] = (invFact[i + 1] * (i + 1)) % MOD;
    }
}

// O(1) combinations calculation
ll nCr(int n, int r) {
    if (r < 0 || r > n) return 0;
    return fact[n] * invFact[r] % MOD * invFact[n - r] % MOD;
}
ll extGCD(ll a, ll b, ll &x, ll &y) {
    if (b == 0) {
        x = 1;
        y = 0;
        return a;
    }
    ll x1, y1;
    ll d = extGCD(b, a % b, x1, y1);
    x = y1;
    y = x1 - y1 * (a / b);
    return d;
}
bool find_any_solution(ll a, ll b, ll c, ll &x0, ll &y0, ll &g) {
    g= extGCD(abs(a), abs(b), x0, y0);
    if (c%g!= 0) {
        return false;
    }

    x0*=c/g;
    y0*=c/g;
    if(a<0)x0= -x0;
    if(b<0)y0= -y0;
    return true;
}

vll sieve(int n) {
    vll primes;
    vector<bool> isPrime(n + 1, true);
    isPrime[0] = isPrime[1] = false;
    for (int i = 2; i <= n; ++i) {
        if (isPrime[i]) {
            primes.push_back(i);
            for (int j = i * 2; j <= n; j += i) isPrime[j] = false;
        }
    }
    return primes;
}

vector<pair<ll, ll>> primeFactors(ll n) {
    vector<pair<ll, ll>> factors;
    for (ll i = 2; i * i <= n; ++i) {
        if (n % i == 0) {
            ll count = 0;
            while (n % i == 0) {
                n /= i;
                count++;
            }
            factors.emplace_back(i, count);
        }
    }
    if (n > 1) {
        factors.emplace_back(n, 1);
    }
    return factors;
}

ll phi(ll n) {
    ll result = n;
    for (ll i = 2; i * i <= n; ++i) {
        if (n % i == 0) {
            while (n % i == 0) {
                n /= i;
            }
            result -= result / i;
        }
    }
    if (n > 1) {
        result -= result / n;
    }
    return result;
}
void swap(ll &a, ll &b){
    ll temp=a;
    a=b;
    b=temp;
}
ll gcd(ll a, ll b) {
    while(b) { 
        a %= b; 
        swap(a, b); 
    } 
    return a; 
}

ll lcm(ll a, ll b) { 
    if (a == 0 || b == 0) return 0;
    return (a / gcd(a, b)) * b; 
}
ll crt(ll r1, ll m1, ll r2, ll m2){
    ll x,y;
    ll g=extGCD(m1,m2,x,y);
    if((r2-r1)%g!=0)return -1;
    ll m=m1/g*m2;
    ll temp=r1+x*((r2-r1)/g)%(m2/g)*m1;
    ll t=(temp%m+m)%m;
    return t;
} 
// Computes Legendre's formula: number of times prime p divides x!
ll multiplicityP(ll x, ll p){
    ll count = 0;
    while(x > 0){
        count += x / p;
        x /= p;
    }
    return count;
}

/* Bitwise */
ll msb(ll n) { return n ? 63 - __builtin_clzll(n) : -1; }

ll bitPos(ll val, ll pos) { return ((1ll << pos) & val) > 0; }
/*segtree*/
struct Node {
    int max_val, max_idx;
    int min_val, min_idx;
};
class SegmentTree {
private:
    int n;
    vector<Node> tree;
    vector<int> arr;

    // Helper to merge two child nodes
    Node merge(const Node& left, const Node& right) {
        if (left.max_idx == -1) return right;
        if (right.max_idx == -1) return left;

        Node parent;
        
        if (left.max_val > right.max_val) {
            parent.max_val = left.max_val;
            parent.max_idx = left.max_idx;
        } else if (right.max_val > left.max_val) {
            parent.max_val = right.max_val;
            parent.max_idx = right.max_idx;
        } else {
            parent.max_val = left.max_val;
            parent.max_idx = min(left.max_idx, right.max_idx);
        }
        if (left.min_val < right.min_val) {
            parent.min_val = left.min_val;
            parent.min_idx = left.min_idx;
        } else if (right.min_val < left.min_val) {
            parent.min_val = right.min_val;
            parent.min_idx = right.min_idx;
        } else {
            parent.min_val = left.min_val;
            parent.min_idx = min(left.min_idx, right.min_idx);
        }

        return parent;
    }

    void build(int node, int start, int end) {
        if (start == end) {
            tree[node] = {arr[start], start, arr[start], start};
            return;
        }
        int mid = start + (end - start) / 2;
        build(2 * node, start, mid);
        build(2 * node + 1, mid + 1, end);
        tree[node] = merge(tree[2 * node], tree[2 * node + 1]);
    }

    void update(int node, int start, int end, int idx, int val) {
        if (start == end) {
            arr[idx] = val;
            tree[node] = {val, idx, val, idx};
            return;
        }
        int mid = start + (end - start) / 2;
        if (idx <= mid) {
            update(2 * node, start, mid, idx, val);
        } else {
            update(2 * node + 1, mid + 1, end, idx, val);
        }
        tree[node] = merge(tree[2 * node], tree[2 * node + 1]);
    }

    Node query(int node, int start, int end, int l, int r) {
        if (r < start || end < l) {
            return {INT_MIN, -1, INT_MAX, -1};
        }
        if (l <= start && end <= r) {
            return tree[node];
        }
        int mid = start + (end - start) / 2;
        Node left_res = query(2 * node, start, mid, l, r);
        Node right_res = query(2 * node + 1, mid + 1, end, l, r);
        
        return merge(left_res, right_res);
    }

public:
    SegmentTree(const vector<int>& input) {
        arr = input;
        n = arr.size();
        tree.resize(4 * n);
        if (n > 0) {
            build(1, 0, n - 1);
        }
    }
    void update(int idx, int val) {
        update(1, 0, n - 1, idx, val);
    }
    Node query(int l, int r) {
        return query(1, 0, n - 1, l, r);
    }
};

/* ------------- main solve function ------------- */

const ll inf=1e18;
void solve(){
    int n,m;
    cin>>n>>m;
    vi a(n);
    for(int i=0; i<n;i++){
        cin>>a[i];
    }
    SegmentTree st(a);
    for(int i=0; i<m;i++){
        int l,r;
        cin>>l>>r;
        l--;r--;
        Node res=st.query(l,r);
        int mx=res.max_val;
        int mxi=res.max_idx;
        int mn=res.min_val;
        int mni=res.min_idx;
        a[mxi]=mn;
        a[mni]=mx;
        st.update(mxi,mn);
        st.update(mni,mx);
    }
    for(int i=0; i<n;i++){
        cout<<a[i]<<" ";
    }
    return;
}

int main(){
    fastio();
    int tt = 1;
    //pre();
    // precompute();
    //cin >> tt;
    while (tt--){
        solve();
        cout <<"\n";
    }
    return 0;
}
