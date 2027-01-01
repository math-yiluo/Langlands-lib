import Langlands.Endoscopy.Tempered.GermFiltrationStatement

/-! # Transport of the filtration and tangent rank between regular representatives -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis Filter

universe g h r

/-- The polar filtration is natural for a simultaneous change of group and Lie
coordinates intertwining the tangent maps, with the corresponding changes
of measures and Whittaker data. -/
def PolarFiltrationCoordinatesStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [ν.IsHaarMeasure]
    (U : Subgroup G) (χ : U →* ℂˣ) (V : Subgroup H) (ξ : V →* ℂˣ)
    {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (ψ : UnitaryAdditiveCharacter F)
    {Y : Type} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y] [TopologicalSpace Y]
    [IsModuleTopology F Y] [MeasurableSpace Y] [BorelSpace Y] [MulAction G Y]
    {Z : Type} [AddCommGroup Z] [Module F Z] [FiniteDimensional F Z] [TopologicalSpace Z]
    [IsModuleTopology F Z] [MeasurableSpace Z] [BorelSpace Z] [MulAction H Z]
    (β : LinearMap.BilinForm F Y) (γ : LinearMap.BilinForm F Z)
    (dY : AdditiveHaarMeasure Y) (dZ : AdditiveHaarMeasure Z)
    (e : OpenPartialHomeomorph Y G) (e' : OpenPartialHomeomorph Z H)
    (b : G ≃ₜ* H) (L : Y ≃L[F] Z) (x : Y) (d : Module.End F Y) (d' : Module.End F Z),
    μ.map b = ν → dY.measure.map L = dZ.measure →
    (∀ g, b g ∈ V ↔ g ∈ U) → (∀ (u : U) (v : V), b u = v → χ u = ξ v) →
    (∀ g : G, ∀ y, L (g • y) = b g • L y) → (∀ y z, β y z = γ (L y) (L z)) →
    (∀ᶠ y in 𝓝 (0 : Y), b (e y) = e' (L y)) → (∀ y, L (d y) = d' (L y)) →
    PolarFiltration.{h,r} ν V ξ ψ γ dZ e' (L x) d' →
    Module.finrank F (LinearMap.range d) = Module.finrank F (LinearMap.range d') ∧
    PolarFiltration.{g,r} μ U χ ψ β dY e x d

end Langlands.Endoscopy.Tempered
