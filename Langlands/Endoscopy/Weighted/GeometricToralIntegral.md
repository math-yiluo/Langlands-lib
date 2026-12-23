# Integrality of toral differentials on the geometric Lie lattice

Let `F` be a nonarchimedean local field with separable closure `K`, let `ν` be the normalized
additive valuation `LocalField.algebraicExtensionAddValuation F K`, and let `B` be an integral
model over `𝒪[F]` of an affine group `G` over `F`. The geometric lattice
`LocalModel.geometricLattice B` is the set of finite sums `∑ aᵢ • yᵢ` in the Lie algebra of
`G_K`, where `ν aᵢ ≥ 0` and each `yᵢ` is the extension to `K` of a vector of
`RationalLie.lattice B`.

## Statements

- `sepIntegers F`: the subring `{x ∈ K | 0 ≤ ν x}` of `K`; `mem_sepIntegers` unfolds
  membership.
- `value_nonneg_of_integer`: elements of `𝒪[F]` have nonnegative valuation in `K`.
- `nonneg_of_aeval_eq_zero_of_coeff`: a root in `K` of a monic polynomial over `K` whose
  coefficients have nonnegative valuation has nonnegative valuation.
- `geometric_toral_integral`: let `TK` be a split torus over `K`, `j : TK ⟶ G_K` a closed
  subgroup embedding, `Y` a vector of the geometric lattice, and `ξ` a tangent vector of `TK`
  with `Y = Ad(g) (dj ξ)` for some `g ∈ G(K)`. Then for every character `χ` of `TK`, the
  differential `dχ(ξ)` (the dual-number part of `χ` evaluated at `ξ`) has nonnegative
  valuation.

The last statement is the geometric form of `ToralIntegral.toralIntegralStatement`
(module `Langlands.Endoscopy.Weighted.ToralIntegralProof`): there the vector is a single
extended lattice vector and the torus is defined over `F`; here it is any vector of the
geometric lattice and the torus is any split torus closed in `G_K`.

## Proof

The proof of `nonneg_of_aeval_eq_zero_of_coeff` is the ultrametric argument of
`ToralIntegral.nonneg_of_aeval_eq_zero`, carried out with the spectral valuation of `K` over
`F`: if `|y| > 1`, the leading term `yᵈ` of `p(y)` strictly dominates the remaining terms, so
`p(y) ≠ 0`.

For `geometric_toral_integral`, choose a closed linear embedding of the model
(`IntegralLinearEmbedding.exists_closedEmbedding`) and let `ρF` be its generic
representation.

1. For a lattice vector `x`, the tangent matrix of `x` under `ρF` is the image of the tangent
   matrix of the model vector (`IntegralExponential.modelTangent_matrix`), so its extension
   to `K` has entries of nonnegative valuation. The tangent matrix is `K`-linear in the Lie
   vector (`MatrixRepresentation.kernelDifferential`), so the tangent matrix `M` of `Y` has
   entries in `sepIntegers F`.
2. Lifting `M` to a matrix over `sepIntegers F` (`Matrix.charpoly_map`) shows that its
   characteristic polynomial is monic with coefficients of nonnegative valuation.
   Conjugation by `g` does not change it (`MatrixRepresentation.tangentMatrix_conjugation`,
   `Matrix.charpoly_mul_comm`), so it is also the characteristic polynomial of the tangent
   matrix of `dj ξ`.
3. This tangent matrix is the tangent matrix of `ξ` in the representation `ρF_K ∘ j` of the
   split torus (`MatrixRepresentation.tangentMatrix_restrict`,
   `MatrixRepresentation.tangentMatrix_baseChange`). From here the argument is that of
   `ToralIntegral.toralIntegralStatement`: the matrix is the combination of the weight
   projectors with the differentials of the corresponding exponent characters as
   coefficients (`Lie.tangentMatrix_splitTorus_weight_sum`); the coefficient of a nonzero
   projector is an eigenvalue, hence a root of the characteristic polynomial, hence of
   nonnegative valuation; the characters whose differential has nonnegative valuation form
   a subgroup; and the weights of a faithful representation generate the character lattice
   (`CharacterRestrictionFiniteIndex.closure_weights_eq_top`, which uses that `ρF_K ∘ j` is a
   closed embedding).
