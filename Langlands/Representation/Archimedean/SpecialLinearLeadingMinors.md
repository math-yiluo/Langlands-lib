# Leading minors as highest weight vectors

This module works in the polynomial model `Poly n = ℂ[x_{jk}]` of the module
`SpecialLinearFischerModel`, where a matrix `X` acts by the derivation `D_X` (`der`) with
`D_X(x_{jk}) = Σ_l X_{lj} x_{lk}`. It shows that the leading principal minors
`Δ_k = det (x_{ab})_{a, b < k}` are highest weight vectors for the upper triangular matrices.
So are the products `w_a = ∏_m Δ_{m+1}^{a_m}`, for any natural numbers `a_m`. On `w_a` the
simple coroot `E_mm - E_{m+1,m+1}` acts by `a_m`. All declarations are in namespace `Langlands.Archimedean.SpecialLinearFischer`. Indices are
`0, …, n - 1`, and `E_{ij}` is the matrix unit `Matrix.single i j 1`.

## Definitions

- `minorMatrix k hk` (for `k ≤ n`): the `k × k` matrix whose `(a, b)` entry is `x_{ba}`, the
  transpose of the leading `k × k` block of the matrix of variables. Its column `c` is the
  row `(x_{c0}, …, x_{c,k-1})`.
- `leadingMinor k hk`: `Δ_k = det (minorMatrix k hk) = det (x_{ab})_{a, b < k}`. For
  `k = 0` this is `1`.
- `hwPoly a` (for `a : Fin n → ℕ`): `w_a = ∏_{m < n} Δ_{m+1}^{a_m}`.

## Results

General derivation identities, for a derivation `D : Derivation R A A` of a commutative
algebra `A` over a commutative ring `R`:

- `derivation_prod`: `D(∏_{i ∈ s} f_i) = Σ_{c ∈ s} (∏_{i ∈ s, i ≠ c} f_i) · D(f_c)`.
- `derivation_det`: `D(det M) = Σ_c det(M with column c replaced by D applied to column c)`,
  for a square matrix `M` over `A`. The proof expands the determinant by the Leibniz formula
  and applies `derivation_prod` to each term.

Eigenvector identities, for a `ℂ`-linear derivation `D : Derivation ℂ (Poly n) (Poly n)` of
the polynomial ring `Poly n` and eigenvalues in `ℂ`:

- `derivation_pow_eigen`: if `D f = e f` with `e ∈ ℂ`, then `D(f^k) = k e f^k` for every
  natural number `k`.
- `derivation_prod_pow_eigen`: if `D f_i = e_i f_i` with `e_i ∈ ℂ` for all `i ∈ s`, then
  `D(∏_{i ∈ s} f_i^{a_i}) = (Σ_{i ∈ s} a_i e_i) ∏_{i ∈ s} f_i^{a_i}` for natural numbers
  `a_i`.

The polynomial model:

- `der_single_X`: `D_{E_ij}(x_{v₁ v₂}) = x_{i v₂}` if `v₁ = j`, and `0` otherwise.
- `der_single_leadingMinor_of_lt`: `D_{E_ij} Δ_k = 0` for `i < j`.
- `der_single_self_leadingMinor`: `D_{E_ii} Δ_k = Δ_k` if `i < k`, and `0` otherwise.
- `leadingMinor_ne_zero`: `Δ_k ≠ 0`. `leadingMinor_isHomogeneous`: `Δ_k` is homogeneous of
  degree `k`.
- `der_single_hwPoly_of_lt`: `D_{E_ij} w_a = 0` for `i < j`.
- `der_single_self_hwPoly`: `D_{E_ii} w_a = (Σ_{m ≥ i} a_m) w_a`.
- `der_simpleCoroot_hwPoly`: `D_{E_mm - E_{m+1,m+1}} w_a = a_m w_a` for `m + 1 < n`.
- `hwPoly_ne_zero`: `w_a ≠ 0`. `hwPoly_isHomogeneous`: `w_a` is homogeneous of degree
  `Σ_m (m + 1) a_m`.

## Proofs

By `der_single_X`, `D_{E_ij}` replaces each variable `x_{jb}` of row `j` by `x_{ib}` and kills
the variables of the other rows. By `derivation_det`, `D_{E_ij} Δ_k` is a sum over the columns
`c < k` of `minorMatrix k hk`. The `c`-th summand is the determinant of the matrix whose
column `c` has been replaced by `D_{E_ij}` of it, and column `c` consists of row `c` of the
variables.

- If `c ≠ j`, the new column is zero, and the summand vanishes.
- If `c = j` and `i < j`, then `i < k`, and the new column equals column `i ≠ c`. The summand
  is a determinant with two equal columns, hence `0`. So `D_{E_ij} Δ_k = 0`.
- If `i = j`, the new column for `c = i` is the old column, so this summand is `Δ_k`; it
  occurs only when `i < k`.

`Δ_k ≠ 0` because evaluating at the identity matrix gives `det 1 = 1`. Homogeneity follows
from the Leibniz formula, each term being a product of `k` variables.

For `w_a`, apply `derivation_prod_pow_eigen` with the eigenvalues `0`, respectively
`1` or `0` according as `i ≤ m` or not (`Δ_{m+1}` involves the index `i` iff `i < m + 1`).
This gives `D_{E_ii} w_a = (Σ_{m ≥ i} a_m) w_a`. The simple-coroot formula is the difference
of two such identities. The degree of `w_a` is `Σ_m (m + 1) a_m` by `IsHomogeneous.prod` and
`IsHomogeneous.pow`.

That products of leading principal minors are highest weight vectors in the polynomial
functions on matrices is classical. The module verifies it directly as above.
