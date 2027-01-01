import Langlands.Endoscopy.Generic.RegularTest

/-! # Transfer of a common regular coefficient -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis Whittaker Tempered
universe g h i j v w o p k l

/-- The stable weighted count may be arbitrary, provided that it is the same
at all target regular orbits. -/
def RegularCountStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [ν.IsHaarMeasure]
    {I : Type i} [Fintype I] {J : Type j} [Fintype J]
    (π : CharacterFamily.{g,i,v} G I) (σ : CharacterFamily.{h,j,w} H J)
    (M : SchwartzBruhat G → SchwartzBruhat H → Prop)
    (U : Subgroup G) (χ : U →* ℂˣ)
    {P : Type p} [Fintype P] (U' : P → Subgroup H) (χ' : ∀ r, U' r →* ℂˣ),
    RegularTest.{g,h,i,j,v,w,o,p,k,l} μ ν π σ M U χ U' χ' →
    ∀ (c : I → ℂ) (t : J → ℂ) (m : ℂ),
    (∀ r, ∑ b, indicator (Nontrivial (functionals (U' r) (χ' r) (σ.rep b))) * t b = m) →
    (∀ f f', M f f' → σ.weighted ν t f' = π.weighted μ c f) →
    ∑ a, indicator (Nontrivial (functionals U χ (π.rep a))) * c a = m

end Langlands.Endoscopy.Generic
