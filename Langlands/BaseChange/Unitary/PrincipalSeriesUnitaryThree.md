# The unitary group in three variables and its Heisenberg coordinates

This module provides the `3 × 3` matrix computations behind the rank-one factor of the
spherical c-function for the middle reflection of an odd-size unramified unitary factor: the
quasi-split unitary group `U(2,1)` of an unramified quadratic extension `B/L`, whose positive
root group is a Heisenberg group (the case of a root `α` with `2α` a root in Casselman, *The
unramified principal series of p-adic groups I. The spherical function*, Compositio Math. 40
(1980), §3). The spherical integral itself is the theorem
`PrincipalSeries.BorelData.IsIwasawa.hasSphericalIntegral_heisenberg` of the module
`PrincipalSeriesHeisenbergStep`, whose hypotheses (a Heisenberg chart, a coroot, Iwasawa
decompositions) are the statements proved here on `GL₃`.

## Matrices of `GL₃`

In the namespace `Langlands.GeneralLinear`, over a commutative ring `R`:

* `upperThree a b d = !![1, a, b; 0, 1, d; 0, 0, 1]`, with its inverse
  `!![1, -a, a d - b; 0, 1, -d; 0, 0, 1]` (`upperThree_val`, `upperThree_inv_val`), the product
  `upperThree_mul`: `n(a, b, d) n(a', b', d') = n(a + a', b + b' + a d', d + d')`, and
  `upperThree_zero`.
* `swapThree`, the permutation matrix of the transposition `(0 2)` (`swapThree_val`), equal to
  its inverse (`swapThree_inv`).
* `diagThree x y z = diag(x, y, z)` for units `x, y, z` (`diagThree_val`, `diagThree_inv_val`,
  `diagThree_mul`, `diagThree_one`, `diagThree_isDiag`) and the torus
  `torusThree : Rˣ →* GL₃(R)`, `x ↦ diag(x, 1, x⁻¹)` (`torusThree_apply`, `torusThree_isDiag`).
* `upperThree_mem_upperUnipotent`; `swapThree_conj_upperThree_val`:
  `w⁻¹ n(a, b, d) w = !![1, 0, 0; d, 1, 0; b, a, 1]`, lower unipotent
  (`swapThree_conj_upperThree_mem_lowerUnipotent`); `torusThree_conj_upperThree`:
  `h(x) n(a, b, d) h(x)⁻¹ = n(x a, x² b, x d)`; `swapThree_inv_conj_torusThree`:
  `w⁻¹ h(x) w = h(x)⁻¹`.
* `swapThree_inv_mul_upperThree`, the Iwasawa factorization over a field: for `b, b' ≠ 0` with
  `b + b' = -a a'`,
  `w⁻¹ n(a, b, -a') = n(a/b', 1/b, -a'/b) · diag(b'⁻¹, -b'/b, b) · w⁻¹ n(a/b, 1/b, -a'/b') w`.
  It is checked entry by entry.

## The unitary group

For a ring automorphism `c` of `R`, `unitaryThree c` is the subgroup of `GL₃(R)` fixed by
`revTwist c` (module `PrincipalSeriesRevTwist`), the unitary group of the antidiagonal
Hermitian form (`mem_unitaryThree`). It contains:

* `upperThree a b (-c(a))` when `c` is an involution and `b + c(b) = -a c(a)`
  (`upperThree_mem_unitaryThree`);
* the Weyl element (`swapThree_mem_unitaryThree`; as an element, `unitaryThreeSwap c`);
* over a field, `diag(x, y, z)` when `x = c(z)⁻¹`, `y = c(y)⁻¹`, `z = c(x)⁻¹`
  (`diagThree_mem_unitaryThree`), in particular `diag(x, 1, x⁻¹)` for `c(x) = x`
  (`torusThree_mem_unitaryThree`).

`upperThree_mem_integralMatrices`, `diagThree_mem_integralMatrices` and
`swapThree_mem_integralMatrices` give integrality (entries of the matrix and of its inverse in
the valuation ring) for integral `a, b, d`, for units `x, y, z` with `x^{±1}, y^{±1}, z^{±1}`
integral, and for `w`. `blockEmbed_swapThree`: placing `w` on three coordinates `ι` gives the
permutation matrix of the transposition `(ι 0, ι 2)`.

## Unramified parameters

In the namespace `Langlands.BaseChange.Unitary`, an `UnramifiedFixedFieldParameter B c L`
extends a `FixedFieldParameter B c L` (module `PrincipalSeriesMiddleStep`: an embedding
`ι : L → B` onto the fixed field of `c` compatible with the valuation rings, a continuous
additive retraction, and a unit `δ` with `c(δ) = -δ`) between nonarchimedean local fields by

* `conj_conj`: `c` is an involution; `ord_conj`: `ord(c x) = ord x`;
* `ord_embed`: `ord_B(ι t) = ord_L t` (the extension is unramified);
* an integral element `traceOne = β` with `β + c(β) = 1` (`traceOne_add_conj`,
  `traceOne_mem_integer`); for an unramified extension the trace of the valuation rings is
  surjective, and in odd residue characteristic one may take `β = 1/2`;
* `residueCardinality_eq`: `q_B = q_L²`.

These are the properties of an unramified quadratic extension `B/L` with its Galois
conjugation `c`. The module takes the parameter as data and does not construct one.
Elementary consequences: `ord_skew` (`ord δ = 0`), `ord_root` (`ord_B(ι(t) δ) = ord_L t`),
`root_coord` and `ord_coord` for skew elements, `ord_mul_conj` (`ord(a c(a)) = 2 ord a`), and
`residueAbsoluteNNReal_embed`: `|ι t|_B = |t|_L²` for the residue-normalized absolute values.
The helpers `ord_eq_zero_of_mem_integer`, `mem_integer_of_ord_eq_zero` relate order zero to
integrality of `x` and `x⁻¹`, and `neg_half_le_iff` states `-⌊k/2⌋ ≤ o ↔ -k ≤ 2o` in
`WithTop ℤ`.

## Heisenberg coordinates

* `heisCorner a t = -a c(a) β + ι(t) δ`, the corner entry, with
  `heisCorner_add_conj`: `b + c(b) = -a c(a)` and `coord_heisCorner_add`: `t` is recovered as
  `coord(b + a c(a) β)`.
* `ord_heisCorner`: `ord b = min(2 ord a, ord t)`. Indeed `ord b ≤ ord(b + c b) = 2 ord a`,
  `ι(t) δ = b + a c(a) β` gives `ord t ≥ ord b`, and the definition gives
  `ord b ≥ min(2 ord a, ord t)`. Hence `mem_level_iff`: `(a, t)` lies in the level set
  `HeisenbergShell.level B L k = {ord a ≥ -⌊k/2⌋, ord t ≥ -k}` exactly when `ord b ≥ -k`.
* `heisElement a t = upperThree a b (-c(a))` in `unitaryThree c` (`heisElement_coe`), with the
  group law `heisElement_mul`: `e(a, t) e(a', t') = e(a + a', t + t' + τ(a, a'))`, where
  `tau a a' = coord(X - c X)`, `X = a' c(a) β` (`root_tau`), and `ord_le_tau`:
  `ord a + ord a' ≤ ord τ(a, a')`; `heisElement_zero`.
* `heisElement_mem_integralMatrices_iff`: `e(a, t)` is integral exactly when `(a, t)` lies in
  level `0`.
* `coroot : Lˣ →* unitaryThree c`, `x ↦ diag(ι x, 1, ι x⁻¹)` (`coroot_coe`), with
  `coroot_conj_heisElement`: `h(x) e(a, t) h(x)⁻¹ = e(ι(x) a, x² t)` and `swap_conj_coroot`:
  `w⁻¹ h(x) w = h(x)⁻¹`.
* `exists_swap_inv_mul_heisElement`: if `ord b = -(m + 1)` and `ord y = m + 1`, then
  `w⁻¹ e(a, t) = U h(y) k` in `unitaryThree c` with `U` upper unipotent and `k` integral. The
  proof applies `swapThree_inv_mul_upperThree` with `a' = c(a)`, `b' = c(b)`; then
  `U = n(a/c(b), 1/b, -c(a)/b)` is unitary, and
  `k = diag(ι(y)⁻¹ c(b)⁻¹, -c(b)/b, ι(y) b) · w⁻¹ n(a/b, 1/b, -c(a)/c(b)) w`. The diagonal
  entries have order `0`, and the entries `a/b`, `1/b`, `c(a)/c(b)` are integral because
  `2 ord a ≥ ord b = -(m + 1)` gives `ord a - ord b ≥ (m + 1)/2 ≥ 0`.
