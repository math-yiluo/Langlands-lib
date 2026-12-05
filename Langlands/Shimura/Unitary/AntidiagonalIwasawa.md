# Iwasawa decomposition for the standard antidiagonal form

Module `Langlands.Shimura.Unitary.AntidiagonalIwasawa`, namespace
`Langlands.Shimura.AntidiagonalIwasawa`.

## Setting

`F` is a field with a valuation `v`, and `c : F →+* F` is an involution (`c (c x) = x`) that
maps the valuation ring into itself. For `n × n` matrices, the antidiagonal adjoint is
`X^*_{ij} = c (X_{rev j, rev i})` (`AntidiagonalCartan.adjoint Fin.revPerm c`), where
`rev i = n - 1 - i`. A similitude is a matrix with `X X^* = μ • 1` for some `μ ≠ 0`. An
integral isometry (`AntidiagonalCartan.IntegralIsometry`) is a matrix with entries of
valuation `≤ 1` and `B B^* = 1`. At a place of the CM field fixed by complex conjugation, the
points of the unitary similitude group of an unramified chart are of this form in matrix
coordinates. The chart level consists of points whose matrix coordinates and inverse
matrix coordinates are integral at every place. An integral isometry at a place fixed
by conjugation gives a level point of multiplier `1` when extended by the identity at
the other places.

## Main result

`antidiagonalIwasawa`: for every similitude `X` there is an integral isometry `B` such that
`X B` is upper triangular. This is the Iwasawa decomposition `G = B K` for the quasi-split
unitary similitude group at such a place.

## Source

This is the classical Iwasawa decomposition for an unramified unitary group with respect to a
hyperspecial maximal compact subgroup. See Cartier, *Representations of p-adic groups: a
survey*, Corvallis I (1979), §3.5 (printed p. 140), source
`cartier-1979-representations-padic-groups`, where `G = PK` is stated for a reductive group with
the special maximal compact subgroup `K` of Bruhat–Tits. The proof
here is a direct matrix argument with isotropic vectors.

## The antidiagonal form

`AntidiagonalCartan` supplies the adjoint product law, `isometry_one`,
`IntegralIsometry.mul`, the support predicate `OffDiagonalOn` and its product law,
and `val_conj`. Its pairing `pairing r c x y = ∑_k c(x_{r k}) y_k` gives the
pairings of columns. `exists_isometry_col` completes an integral isotropic vector
with coordinate `1` at a paired index `f` to the `f`-th column of an integral
isometry supported on `s`. By `isotropic_lt`, the fixed coordinate of an isotropic
vector cannot strictly dominate every paired coordinate. `exists_paired_perm` and
`perm_isometry` provide permutation isometries. `permMatrix_inv_apply` gives the
entries of an inverse permutation matrix.

## Proof

- `Thr t Y`: the entries of `Y` in rows `> t` and columns `≤ t` vanish. `Thr.mul`: this
  condition is stable under products. `Thr.of_mul_eq_one`: it passes to a right inverse,
  by Mathlib's `Matrix.blockTriangular_inv_of_blockTriangular` with the two blocks `≤ t` and
  `> t`.
- `middle n a` is the set of indices `a ≤ i ≤ n - 1 - a`, which `rev` preserves
  (`rev_mem_middle`). `IsTri a Y` means `Thr t Y` for all `t < a` and all `t ≥ n - 1 - a`:
  `Y` is upper triangular outside the square block on `middle n a`. `IsTri 0` holds for every
  matrix, and `IsTri ⌊n/2⌋` is upper triangularity. `OffDiagonalOn.thr`: a matrix supported
  on the middle block satisfies the conditions of `IsTri a`.
- `exists_step`: let `Y` be a similitude with `IsTri a Y` and `2a + 2 ≤ n`. Then there is an
  integral isometry `k` with `IsTri (a + 1) (Y k)`. Proof:
  1. Let `u_l = c(Y_{rev a, rev l})`, the column `a` of `Y^*`, so `Y u = μ e_a`. The
     triangularity of `Y` gives `u_l = 0` for `l > n - 1 - a`. Let `w₀` be `u` with the
     coordinates `l < a` set to zero. Then `w₀` is supported on the middle block and
     `(Y w₀)_i = μ δ_{ia}` for `i ≥ a`. It is isotropic, because its pairing with itself
     equals that of `u`, which is the entry `(rev a, a)` of `Y Y^* = μ • 1`.
  2. Choose a coordinate of maximal valuation. By `isotropic_lt` it can be taken at a paired
     index `f`. Then `w = w₀ / w₀(f)` is integral with `w(f) = 1`.
  3. `exists_isometry_col` gives an integral isometry `U` supported on the middle block with
     column `f` equal to `w`. A permutation isometry moves column `f` to column `a`, which gives
     `k`. Then `(Y k)_{ia} = 0` for `i > a`, so `Thr a (Y k)` holds.
  4. `Y k` is again a similitude, so its inverse is `μ⁻¹ (Y k)^*`. By `Thr.of_mul_eq_one` the
     column `a` of `(Y k)^*` vanishes below `a`. Read through the adjoint, this says that the
     row `n - 1 - a` of `Y k` vanishes left of the diagonal. This gives `Thr (n - 2 - a)`, and
     with the conditions inherited from `Y` it gives `IsTri (a + 1) (Y k)`.
- `antidiagonalIwasawa` applies `exists_step` for `0 ≤ a < ⌊n/2⌋` and multiplies the
  isometries, reaching `IsTri ⌊n/2⌋` and hence upper triangularity.
