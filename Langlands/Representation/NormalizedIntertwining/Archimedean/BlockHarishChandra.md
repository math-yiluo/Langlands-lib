# Blocks as `(𝔤_ℂ, K)`-modules of `glReal n` and `glComplex n`

The blocks `Block F n` of the module
`Langlands.Representation.NormalizedIntertwining.Archimedean.Basic` carry a
`(𝔤𝔩_n(F)_ℂ, U_n(F))`-module structure `(b.gkRep, b.gkLie)` with `b.gkRep` a representation of
`U_n(F) = Matrix.unitaryGroup (Fin n) F`, the group of matrices `g` with `g* g = 1`: the
orthogonal group `O(n)` for `F = ℝ` and the unitary group `U(n)` for `F = ℂ`; and `b.gkLie` a Lie algebra map out of `ℂ ⊗_ℝ 𝔤𝔩_n(F)`. The
general theory of real reductive groups (`Langlands.RealReductive.RealReductiveGroup`) uses
instead `R.maximalCompact` and `R.complexLieAlgebra = ℂ ⊗_ℝ R.lieAlgebra`. This module
translates between the two.

## Contents

Throughout, `R : RealReductiveGroup (Matrix (Fin n) (Fin n) F) (GeneralLinear n F)` is a real
reductive group structure on `GL_n(F)` with

- `hK : ∀ g, g ∈ R.maximalCompact ↔ g ∈ unitaryCompact F n` (the maximal compact subgroup is
  the group of matrices `g` with `g* g = 1`, that is `O(n)` for `F = ℝ` and `U(n)` for `F = ℂ`),
  and
- `hU : ∀ g, R.toUnits g = g` (the embedding into the units of the matrix algebra is the
  identity).

Declarations:

- `complexInclusion R : R.complexLieAlgebra →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) F`, the base
  change of the inclusion `R.lieAlgebra ⊆ 𝔤𝔩_n(F)`, with `complexInclusion_tmul`.
- `toUnitaryMatrix R hK : R.maximalCompact →* Matrix.unitaryGroup (Fin n) F`, with
  `coe_toUnitaryMatrix` (the underlying matrix is unchanged) and `continuous_toUnitaryMatrix`.
- `isGKModule_comp`: a `(𝔤𝔩_n(F), U_n(F))`-module `(ρ, π)` whose vectors are `U_n(F)`-finite, whose
  coefficients `k ↦ ℓ(ρ(k) v)` are continuous and differentiable along curves with derivative
  given by `π(1 ⊗ X)`, and which satisfies `ρ(k) π(1 ⊗ X) = π(1 ⊗ k X k*) ρ(k)` — the
  hypotheses that the Library's `IsRealGKModule` and `IsComplexGKModule` conditions supply —
  gives the `(𝔤_ℂ, K)`-module `(ρ ∘ toUnitaryMatrix, π ∘ complexInclusion)` for `R`, in the
  sense of `RealReductiveGroup.IsGKModule`.
- `Block.isGKModule_comp`: the case of a block, the four hypotheses coming from the lemmas
  `kFiniteRep_isFiniteVector`, `kFiniteRep_continuous`, `kFiniteRep_hasDerivAt` and
  `kFiniteRep_kFiniteLie` of the module `Langlands.Representation.Archimedean.PrincipalSeriesGKModule`.
- `glReal_mem_maximalCompact_iff n`, `glComplex_mem_maximalCompact_iff n`: `hK` for the
  Library's structures `glReal n` and `glComplex n`. (`hU` for them is `glReal.toUnits_apply n`
  and `glComplex.toUnits_apply n`.)

## Proof

Finiteness: the `K`-orbit of `v` under `ρ ∘ toUnitaryMatrix` lies in the `U_n(F)`-orbit span of
`v`. Differentiability: a curve `γ` in `R.maximalCompact` with derivative `Y ∈ R.lieAlgebra` at
`0` (the derivative is taken through `R.toUnits`, which is the identity by `hU`) has entrywise
derivatives `Y i j`, obtained by composing with the continuous linear entry map. Equivariance:
by `TensorProduct.inductionOn`, the adjoint action of `R.harishChandraPair` on `z ⊗ Y` is
`z ⊗ k Y k⁻¹`, and `k⁻¹ = k*` for a unitary `k` (`Units.eq_inv_of_mul_eq_one_right` and
`Unitary.star_mul_self_of_mem`). The descriptions of the maximal compact subgroups of `glReal n`
and `glComplex n` follow from `mem_maximalCompact_iff_dagger_mul_self` and
`Matrix.mem_unitaryGroup_iff'`.
