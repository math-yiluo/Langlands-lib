# Transport of `(𝔤, K)`-modules along linear isomorphisms

For a Harish-Chandra pair `P : HarishChandraPair K L` (module
`Langlands.Representation.Archimedean.HarishChandraPair`), a `(𝔤, K)`-module `(ρ, π)` on a
complex vector space `V` and a linear isomorphism `e : V ≃ₗ[ℂ] W`, this module carries the
structure to `W` by conjugation.

## Declarations

- `Langlands.Clifford.transportRep e ρ : Representation ℂ K W`, `k ↦ e ρ(k) e⁻¹`, with `transportRep_apply`.
- `transportLie e π : L →ₗ⁅ℂ⁆ Module.End ℂ W`, `X ↦ e π(X) e⁻¹`, with `transportLie_apply`.
- `transportIntertwining e ρ`: `e` as an intertwining map from `ρ` to `Langlands.Clifford.transportRep e ρ`.
- `isGKModule_transport`: `P.IsGKModule ρ π → P.IsGKModule (Langlands.Clifford.transportRep e ρ) (transportLie e π)`.
  The four conditions of `HarishChandraPair.IsGKModule` transfer one by one: the `K`-span of `w`
  is the image under `e` of the `K`-span of `e⁻¹ w`, hence finite-dimensional; the coefficients
  `k ↦ ℓ(e ρ(k) e⁻¹ w)` and their derivatives are coefficients of `ρ` for the functional
  `ℓ ∘ e`; and the compatibility `ρ(k) π(X) ρ(k)⁻¹ = π(Ad(k) X)` is preserved by conjugation.
- `lift_transportLie`, `lift_transportLie_apply`: the extension of `transportLie e π` to the
  universal enveloping algebra is the extension of `π` conjugated by `e`. Both are algebra maps
  agreeing on `L`, so `UniversalEnvelopingAlgebra.hom_ext` applies.

## Use

Unitary globalization (`Langlands.RealReductive.UnitaryGlobalizationStatement`) provides a
linear isomorphism from a `(𝔤_ℂ, K)`-module onto the smooth `K`-finite vectors of a unitary
representation. Transport along it gives the `(𝔤_ℂ, K)`-module structure on those vectors that
the determination of coefficients (`Langlands.RealReductive.AnalyticMatrixCoefficientStatement`)
takes as input; see the module
`Langlands.Representation.NormalizedIntertwining.Archimedean.BlockMatrixCoefficientReductionProof`.
