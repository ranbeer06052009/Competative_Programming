#include <iostream>
#include <vector>
#include <cmath>
#include <numeric>
#include <cassert>

using namespace std;
typedef __int128_t ll; // Use 128-bit integer to prevent overflow during multi-dim reductions

// Extended Euclidean Algorithm
ll extGCD(ll a, ll b, ll &x, ll &y) {
    if (b == 0) {
        x = 1; y = 0;
        return a;
    }
    ll x1, y1;
    ll d = extGCD(b, a % b, x1, y1);
    x = y1;
    y = x1 - y1 * (a / b);
    return d;
}

// Generalized N-Dimensional Hermite Normal Form Reducer
struct HNF_Reducer {
    int N;
    // Lower triangular matrix representation: basis[i][j] where i >= j
    // Represents a system where row i has its leading non-zero element at column i
    vector<vector<ll>> basis;

    HNF_Reducer(int dims) : N(dims) {
        basis.assign(N, vector<ll>(N, 0));
    }

    // Adds a new N-dimensional column vector to the lattice and reduces to HNF
    void add_vector(vector<ll> v) {
        assert((int)v.size() == N);

        for (int i = 0; i < N; ++i) {
            if (v[i] == 0) continue;

            // If the current slot on the diagonal is empty, place the vector component here
            if (basis[i][i] == 0) {
                for (int j = i; j < N; ++j) {
                    basis[j][i] = v[j];
                }
                // Ensure the pivot element is positive
                if (basis[i][i] < 0) {
                    for (int j = i; j < N; ++j) basis[j][i] = -basis[j][i];
                }
                // Back-reduce elements to the left of the new pivot
                reduce_row(i);
                return;
            }

            // If a pivot already exists, merge the current vector component with it using extGCD
            ll x, y;
            ll g = extGCD(basis[i][i], v[i], x, y);

            // Compute the linear combinations for all elements lower down in the columns
            ll matrix_det_factor_1 = basis[i][i] / g;
            ll matrix_det_factor_2 = v[i] / g;

            for (int j = i; j < N; ++j) {
                ll old_basis_j = basis[j][i];
                ll old_v_j = v[j];

                // Update the basis column
                basis[j][i] = old_basis_j * x + old_v_j * y;
                // Update the incoming vector column (orthogonalized component)
                v[j] = old_basis_j * matrix_det_factor_2 - old_v_j * matrix_det_factor_1;
            }
            
            // Re-verify canonical positivity of the pivot
            if (basis[i][i] < 0) {
                for (int j = i; j < N; ++j) basis[j][i] = -basis[j][i];
            }
            
            // Clean up elements to the left of the pivot row
            reduce_row(i);
        }
    }

    // Validates if an N-dimensional target coordinate is fully reachable by the lattice
    bool is_reachable(const vector<ll>& target) {
        assert((int)target.size() == N);
        vector<ll> t = target;
        
        // Forward back-substitution to find integer coefficients
        for (int i = 0; i < N; ++i) {
            if (basis[i][i] == 0) {
                if (t[i] != 0) return false;
                continue;
            }
            if (t[i] % basis[i][i] != 0) return false;
            
            ll factor = t[i] / basis[i][i];
            for (int j = i; j < N; ++j) {
                t[j] -= factor * basis[j][i];
            }
        }
        return true;
    }

private:
    // Enforces the canonical HNF property: 0 <= basis[row][col] < basis[row][row]
    void reduce_row(int r) {
        for (int c = 0; c < r; ++c) {
            if (basis[c][c] == 0) continue;
            ll quotient = basis[r][c] / basis[c][c];
            if (basis[r][c] < 0 && basis[r][c] % basis[c][c] != 0) quotient--;

            for (int i = r; i < N; ++i) {
                basis[i][c] -= quotient * basis[i][r];
            }
        }
    }
};

int main() {
    // Instantiate a 3D Lattice Reducer
    HNF_Reducer lattice(3);

    // 1. Add vector: (2, 4, 0)
    cout << "Adding jump vector: (2, 4, 0)\n";
    lattice.add_vector({2, 4, 0});

    // 2. Add vector: (0, 3, 6)
    cout << "Adding jump vector: (0, 3, 6)\n\n";
    lattice.add_vector({0, 3, 6});

    // Test Point A: (4, 11, 6)
    // Can be made by: 2*(2, 4, 0) + 1*(0, 3, 6) = (4, 11, 6) -> Should be reachable!
    vector<ll> pointA = {4, 11, 6};
    cout << "Is point (4, 11, 6) reachable? " 
         << (lattice.is_reachable(pointA) ? "YES" : "NO") << "\n";

    // Test Point B: (2, 5, 2)
    // No integer combination can produce this point -> Should be unreachable!
    vector<ll> pointB = {2, 5, 2};
    cout << "Is point (2, 5, 2) reachable? " 
         << (lattice.is_reachable(pointB) ? "YES" : "NO") << "\n";

    return 0;
}

