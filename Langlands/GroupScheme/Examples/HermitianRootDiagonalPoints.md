# Diagonal rational points of the weighted Hermitian `SU_3`

Let `L/k` be a separable quadratic extension with conjugation `σ = SU3Root.conjugation k L`, and
let `H` be a diagonal Hermitian form with one middle index (`Unit`). The group
`G = HermitianRoot.SchemeModel.groupScheme k L H w hw` is the special unitary group of the
Hermitian form on `L^3` with a hyperbolic plane and middle coefficient `-(w () : L)`. Its
rational points are matrices over `L` through `HermitianRoot.SchemeModel.rationalMatrixEquiv`.
The indices are ordered first, middle, last (`Sum.inl ()`, `Sum.inr (Sum.inl ())`,
`Sum.inr (Sum.inr ())`). The Gram matrix `HermitianRoot.gram H` pairs the first and the last
index and has `-H.weight () = -(w () : L)` at the middle index.

This module collects facts about rational points whose matrix is diagonal.

## Declarations

* `diagonal_preservesForm_relations`: a diagonal matrix `diag(d₁, d₂, d₃)` that preserves the
  form (`HermitianRoot.PreservesForm`) satisfies `σ(d₁) d₃ = 1` and `σ(d₂) d₂ = 1`, provided
  the middle weight is nonzero.
* `diagonal_torus_preservesForm`: for `x ≠ 0` the matrix `diag(σ(x)⁻¹, σ(x) x⁻¹, x)` preserves the
  form.
* `last_conj_of_mul_last_eq_one`: if `diag(d₁, d₂, d₃)` preserves the form and `d_a d₃ = 1` for
  some index `a`, then `σ(d₃) = d₃` or `σ(d₃) d₃ = 1`.
* `rationalMatrix k L H w hw P` (abbreviation): the matrix over `L` of a rational point `P`.
* `weight_ne_zero`: the middle weight is nonzero, since it is the value of the unit `w ()`.
* `exists_mul_last_eq_one`: if the matrix of `P` is diagonal and `P N P = N` for a rational
  point `N`, then `d_a d₃ = 1` for some index `a`, where `d` is the diagonal of `P`.
* `baseTestMap a`, `comp_eq_baseTestMap_comp`, `pointsEquiv_rationalCoeffEquiv`: a test point
  `a ≫ P` of a rational point `P` is the restriction of the base-test point of `P`. The tensor
  matrix of that base-test point is the matrix of `P` mapped by the inverse of
  `SU3Root.SchemeModel.rationalCoefficientEquiv`.
* `mem_torusCentralizer_of_diagonal`: a rational point with diagonal matrix lies in the
  centralizer `torusCentralizer` of the split diagonal cocharacter `t ↦ diag(t, 1, t⁻¹)`
  (`HermitianRoot.SchemeModel.cocharacter`).
* `torusUnit k x`, `torusUnit_mem`, `torusPoint k L H w hw x`, `rationalMatrix_torusPoint`: for
  `x ∈ L^×`, the rational point of `G` with matrix `diag(σ(x)⁻¹, σ(x) x⁻¹, x)`, which has
  determinant one and preserves the form.
* `torusPoint_mem_torusCentralizer`: these points lie in the centralizer of the split diagonal
  cocharacter.

## Proofs

The two relations of `diagonal_preservesForm_relations` are the entries at
(first, last) and (middle, middle) of the identity `M^* J M = J`. They are computed by `simp`
from `HermitianRoot.gram` and `Matrix.mul_apply`. The middle relation is cancelled by the nonzero
weight. `diagonal_torus_preservesForm` checks the nine entries in the same way, using
`σ(σ(x)) = x` (`SU3Root.conjugation_involutive`).

`last_conj_of_mul_last_eq_one` treats the three indices.

* If `d₁ d₃ = 1`, then `σ(d₁) = d₁` by the first relation, and applying `σ` to `d₁ d₃ = 1`
  gives `σ(d₃) = d₃`.
* If `d₂ d₃ = 1`, then `σ(d₃) d₃ = σ(d₂ d₃)(d₂ d₃) / (σ(d₂) d₂) = 1`.
* If `d₃² = 1`, then `d₃ = ±1` is fixed by `σ`.

`exists_mul_last_eq_one` maps `P N P = N` through the multiplicative equivalence
`rationalMatrixEquiv`, so `diag(d) A diag(d) = A` for the matrix `A` of `N`. The last column of
the invertible matrix `A` has a nonzero entry `A_{a,3}`: otherwise the `(3, 3)` entry of
`A⁻¹ A = 1` would vanish. Comparing `(a, 3)` entries gives `d_a A_{a,3} d₃ = A_{a,3}`.

`mem_torusCentralizer_of_diagonal` checks the definition of `torusCentralizer` on every test
scheme `V`. A test point `a ≫ P` has the tensor matrix of the base-test point of `P` restricted
along `baseTestMap a` (`HermitianRoot.SchemeModel.pointsEquiv_naturality`), and this matrix is
diagonal. The cocharacter has the diagonal matrix `diagonalMatrix` on every test
(`HermitianRoot.SchemeModel.pointsEquiv_cocharacter_val`). Diagonal matrices commute, and
`HermitianRoot.SchemeModel.pointsEquiv` is injective.

`torusUnit` inverts entrywise. Its determinant is `σ(x)⁻¹ · σ(x) x⁻¹ · x = 1`.
`rationalMatrix_torusPoint` is `MulEquiv.apply_symm_apply`.

These are derived matrix computations in the Library's unitary model, with no literature
assertion of their own. Mathematically, the diagonal torus of this special unitary group is
`{diag(σ(x)⁻¹, σ(x) x⁻¹, x) : x ∈ L^×} ≅ L^×`. An element conjugate to its inverse by an element
of the group has last entry fixed by `σ` or of norm one.
