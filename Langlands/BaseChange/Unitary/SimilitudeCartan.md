# The Cartan decomposition of unramified unitary similitude groups

The module `Langlands.BaseChange.Unitary.SimilitudeCartan` proves the Cartan decomposition
`G = K · T · K` for the similitude group `C.G` of a similitude model `C` (antidiagonal
Hermitian form over an unramified product of local fields), where `K = C.K` is the
hyperspecial level (units of the integral matrix order) and `T = C.T` is the diagonal
subgroup. This is the decomposition used for the spherical Hecke algebra of an unramified
group with hyperspecial level (Cartier 1979, §2 before Theorem 2.7, printed p. 132, and
§4.2, printed p. 148), made explicit for these groups.

## Matrix identities

For a similitude model `C` over a commutative topological ring `S`:

- `adjoint_entry`: the adjoint of `A` has entry `c_w(A_{bar w}(rev j, rev i))` at
  `(w, i, j)`, where `c_w : B_{bar w} ≃+* B_w` is the conjugation of the unitary datum.
- `adjoint_congr`, `adjoint_eq_one_of`: the adjoint at `w` depends only on the matrix at
  `bar w`; it is one when the matrix at `bar w` is one.
- `adjoint_fixed`: at an index with `bar w = w`, the adjoint at `w` is the antidiagonal
  adjoint `AntidiagonalCartan.adjoint Fin.revPerm (fixedConj w)` of the matrix at `w`.
- `matrixUnit_mul_adjoint` and `matrixUnit_mul_adjoint_at`: a point `g` satisfies
  `g · g* = ν(g)`, and at index `w` its matrix times its adjoint is the scalar `ν(g)_w`;
  `scalar_multiplier_ne_zero` says this scalar is nonzero.
- `eq_one_at_bar`: a self-adjoint matrix that is one at `w` is one at `bar w`.
- `isDiag_bar`: a point whose matrix is diagonal at `w` is diagonal at `bar w`.
- `adjoint_mul_self_of_mul_adjoint`: `A · A* = 1` implies `A* · A = 1`.
- `fixedConj_fixedConj` and `valuation_fixedConj_le_one`: at a fixed index the field
  automorphism `fixedConj w` is an involution and preserves the valuation ring.
- `one_mem_integers`: the entries of the identity matrix are integral.

## Points of the level

- `ofIsometry A hA` is the point with matrix `A` and multiplier one, for `A · A* = 1`;
  `matrixUnit_ofIsometry` recovers `A`.

From here on `S` is moreover a Hausdorff topological ring and `n ≠ 0`, so that `K` is
defined.

- `ofIsometry_mem_K`: `ofIsometry A hA` lies in `K` when `A` is integral.
- `exists_K_of_fixed`: at a fixed index `w`, an integral isometry of the antidiagonal form
  over `B_w`, extended by one at the other indices, is a point of `K`.
- `exists_K_of_split`: at an index with `bar w ≠ w`, an invertible matrix `k` over `B_w`
  with `k` and `k⁻¹` integral extends to a point of `K` equal to `k` at `w`, equal to
  `c_w⁻¹` of the reversed transpose of `k⁻¹` at `bar w`, and one elsewhere; the equation
  at `bar w` follows from `eq_one_at_bar`.

## Diagonalization

- `reduce_fixed`: at a fixed index, the antidiagonal Cartan decomposition
  (`AntidiagonalCartan.antidiagonalCartan`) gives `a, b ∈ K`, trivial at the other
  indices, with `a g b` diagonal at `w`.
- `reduce_split`: at a split index, the Cartan decomposition of `GL_n(B_w)`
  (`GeneralLinear.Cartan.exists_cartan`) gives `a, b ∈ K`, trivial outside `{w, bar w}`,
  with `a g b` diagonal at `w`.
- `exists_diagonal`: induction over finite sets of indices closed under `bar`, using
  `isDiag_bar` at the conjugate index, gives `a, b ∈ K` with `a g b` diagonal at every
  index.
- `cartan`: every `g : C.G` is `k₁ * t * k₂` with `k₁, k₂ ∈ C.K.subgroup` and
  `t ∈ C.T`.
