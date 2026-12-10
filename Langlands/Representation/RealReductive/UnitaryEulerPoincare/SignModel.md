# The holomorphic model of `GL_{m+1}(ℂ)` of highest weight `κ`

The module `Langlands.Representation.RealReductive.UnitaryEulerPoincare.SignModel` packages, for a
decreasing `κ : Fin (m + 1) → ℤ`, the holomorphic irreducible representation `M` of
`GL_{m+1}(ℂ) = ComplexGroup (m + 1)` of highest weight `κ` as a homomorphism into invertible
matrices, together with its differential as a representation of
`HarrisUnitaryLieAlgebra (m + 1) Unit`.

## Definitions and results

- `matrixRep ρ`: the representation on `ι → ℂ` of a homomorphism `ρ` into `GL_ι(ℂ)`.
- `hasDerivAt_linear_mulVec`: if the entries of a matrix curve `A(t)` have derivatives `A'` at
  `t₀`, then `t ↦ ℓ(A(t) v)` has derivative `ℓ(A' v)` for every vector `v` and linear functional `ℓ`.
- `modelExp κ`, `modelShift κ`, `modelDim κ`: the exponents (`weightExponents`), the determinant
  twist (`weightShift`) and the dimension (`hwDim`) of the polynomial model of
  `Langlands.Representation.GLHighestWeight` attached to `κ`; `modelWeight`: exponents plus
  twist recover `κ` when `κ` is decreasing (`hwWeight_weightExponents`).
- `modelHom κ : ComplexGroup (m + 1) →* GL_{modelDim κ}(ℂ)`: the determinant-twisted polynomial
  model `hwTwist` of `Langlands.Representation.GLHighestWeight.DeterminantTwist`. It is defined for
  every `κ`, but has highest weight `κ` only when `κ` is decreasing: `weightExponents` truncates
  negative adjacent differences to `0`.
- `modelLieMatrix κ Z` (additive, homogeneous, commutator-preserving, zero at zero) and
  `modelLie κ`: the differential of the model, a Lie algebra homomorphism into the endomorphisms
  of `Fin (modelDim κ) → ℂ`.
- `hasDerivAt_modelHom`: along a curve `γ` with `γ(0) = 1` whose entries have the entries of `Z` as
  derivatives at `0`, the entries of `M(γ(t))` have the entries of `modelLieMatrix κ Z` as
  derivatives at `0`.
- `modelVector κ` (nonzero) and `modelLieMatrix_mulVec_modelVector`: upper triangular matrices act on
  this vector through the weight `κ`.
- `modelLieMatrix_irreducible`: no proper nonzero subspace is stable under the differential
  (`hwTwistLie_irreducible`); `adjoin_range_modelLieMatrix`: by Burnside's theorem
  (`matrix_irreducible_iff_adjoin_eq_top`,
  `Langlands.Representation.Plancherel.FiniteMatrixOpennessProof`), the matrices of the differential
  generate the full matrix algebra.
- `modelLie_irreducible_highestWeight κ hκ`: the differential `modelLie κ` is irreducible
  (`IsIrreducibleLieRepresentation`) and has highest weight `κ` (`IsHarrisUnitaryHighestWeight`).

## Sources

The polynomial model with determinant twist and its irreducibility are those of the Library
modules `Langlands.Representation.GLHighestWeight.DeterminantTwist` and
`DeterminantTwistDerivative`; this module only restates them for `ComplexGroup (m + 1)` and the
Lie algebra `HarrisUnitaryLieAlgebra (m + 1) Unit`. The existence of a holomorphic representation of
`GL_n(ℂ)` with differential of highest weight `κ` is the first step of the item *(0)* of the
derivation in the Markdown page of `UnitaryEulerPoincareAssociationStatement`.
