import Langlands.Endoscopy.Tempered.OrdinaryCoefficientStatement
import Langlands.Endoscopy.Tempered.OrbitPatchCoordinatesStatement

/-! # Transport of Whittaker approximations in compatible charts -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis Filter

universe g h f y z r

/-- Pull the Whittaker lattices, including the compact types and the common
phases, back to a germ in different group and Lie algebra coordinates. -/
def WhittakerLatticeCoordinatesStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [ν.IsHaarMeasure]
    (U : Subgroup G) (χ : U →* ℂˣ) (V : Subgroup H) (ξ : V →* ℂˣ)
    {F : Type f} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (ψ : UnitaryAdditiveCharacter F)
    {Y : Type y} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y] [TopologicalSpace Y]
    [IsModuleTopology F Y] [MeasurableSpace Y] [BorelSpace Y] [MulAction G Y]
    {Z : Type z} [AddCommGroup Z] [Module F Z] [FiniteDimensional F Z] [TopologicalSpace Z]
    [IsModuleTopology F Z] [MeasurableSpace Z] [BorelSpace Z] [MulAction H Z]
    {β : LinearMap.BilinForm F Y} {γ : LinearMap.BilinForm F Z}
    (hs : β.IsSymm) (hn : β.Nondegenerate) (hs' : γ.IsSymm) (hn' : γ.Nondegenerate)
    (dY : AdditiveHaarMeasure Y) (dZ : AdditiveHaarMeasure Z)
    (e : OpenPartialHomeomorph Y G) (e' : OpenPartialHomeomorph Z H)
    (b : G ≃ₜ* H) (L : Y ≃L[F] Z) (x : Y) (D : Distribution Y) (R : Distribution Z) (d : ℕ),
    μ.map b = ν → dY.measure.map L = dZ.measure →
    (∀ g, b g ∈ V ↔ g ∈ U) → (∀ (u : U) (v : V), b u = v → χ u = ξ v) →
    (∀ g : G, ∀ y, L (g • y) = b g • L y) → (∀ y w, β y w = γ (L y) (L w)) →
    (∀ᶠ y in 𝓝 (0 : Y), b (e y) = e' (L y)) →
    (∀ φ, R φ = D (Hecke.TestFunction.pullback L.toHomeomorph φ)) →
    WhittakerLattices.{h,z,f,r} ν V ξ ψ hs' hn' dZ e' (L x) R d →
    WhittakerLattices.{g,y,f,r} μ U χ ψ hs hn dY e x D d

end Langlands.Endoscopy.Tempered
