# The compact Lie algebra action on the tangent quotient and its differentials

Module `Langlands.Shimura.Unitary.HarrisUnitaryTangentLieDifferential`, namespace
`Langlands.Shimura`.

This module supplies differentiability statements, in the form of the derivative clause of a
`(𝔤, K)`-module (every matrix coefficient `t ↦ ℓ (κ (γ t) v)` along a tangent curve `γ` of `X` has
derivative `ℓ (ρ X v)` at `0`), for the representations of the compact group of the Harris unitary
pair `harrisUnitaryStabilizerPair n I d` that build the compact source of the relative cochains.

## General constructions

- `hasDerivAt_tprod_of_hasDerivAt`: if two representations have weak derivatives `A` and `B` along
  a curve through `1` (the second factor finite-dimensional), their tensor product has weak
  derivative `A ⊗ 1 + 1 ⊗ B`. Pure tensors use the product rule `hasDerivAt_tmul`.
- `hasDerivAt_dual_of_hasDerivAt_inv`: if the operators along the inverse curve have weak derivative
  `−A` on a finite-dimensional space, the contragredient has weak derivative `−Aᵀ`.
- `transportRepresentation e σ`: the representation `g ↦ e ∘ σ g ∘ e⁻¹` transported along a linear
  equivalence `e`. `congr_tprod_transportRepresentation`: `e ⊗ 1` intertwines `σ ⊗ τ` with the
  transported tensor product. `hasDerivAt_transportRepresentation`: transport conjugates weak
  derivatives. `circleWeightSpace_conj`: the circle weight spaces of a conjugated circle action
  are the images of the original ones.

## The tangent quotient

Write `𝔲 = ∏_{i ∈ I} 𝔤𝔩_n(ℂ)` and `𝔨 = harrisUnitaryCompactLie n I d`, and let
`T = 𝔲 / 𝔨` be the tangent quotient of the pair.

- `harrisUnitaryTangentLie d`: the adjoint action of `𝔨` on `𝔲 / 𝔨`
  (`harrisUnitaryTangentLie_apply_mkQ`: `X · [y] = [⁅X, y⁆]`), a Lie algebra homomorphism since
  `𝔨` is a Lie subalgebra.
- `hasDerivAt_harrisUnitaryTangentAction`: the tangent action of the compact group differentiates
  to it, by the property `hasDerivAt_ad` of compatible pairs
  (`harrisUnitaryStabilizerPair_isCompatible`).
- `harrisUnitaryTangentExteriorLie d q`: the derivation action on `Λ^q(𝔲/𝔨)`
  (`exteriorPowerLieHom`), and `hasDerivAt_harrisUnitaryTangentExteriorAction`: the exterior tangent
  action differentiates to it (`hasDerivAt_exteriorPower_map`).

## Inverse curves

`harrisUnitaryStabilizerPair_isTangent_inv`: if `γ` is a tangent curve of `X`, then `t ↦ γ(t)⁻¹`
is a tangent curve of `−X`. The inverse of a unitary element is its image under the involution
`σ = harrisArchimedeanInvolution n I d`; `σ` is real-linear, hence differentiable, and tangent
vectors lie in the real form, where `σ X = −X`.
