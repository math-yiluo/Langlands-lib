import Langlands.Endoscopy.Generic.TwistedOrbitalDescent

/-! # Fixed and twisted centralizers from the tensor fiber formula -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis TraceFormula QuotientIntegration Tempered BaseChange

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe g h

/-- On the descent domain, twisted transporters are ordinary transporters in
fixed coordinates. Pulling back a two-sided centralizer measure also gives a
normalized quotient for the fixed group. -/
def FiberCentralizersStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [TotallyDisconnectedSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    (ν : Measure H) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    (θ : MulAut G) (ι : H →* G) (V : Set H) (δ : ℝ)
    (P : SchwartzBruhat G →ₗ[ℂ] SchwartzBruhat H →ₗ[ℂ] SchwartzBruhat G),
    Topology.IsClosedEmbedding ι → (∀ j, θ (ι j) = ι j) → δ ≠ 0 → TwistedFibers ν θ ι V δ P →
    ∀ m ∈ V,
      (∀ n ∈ V, ∀ x : G, x⁻¹ * ι m * θ x = ι n ↔ ∃ j : H, ι j = x ∧ j⁻¹ * m * j = n) ∧
      let C := twistedCentralizer (MonoidHom.id H) m
      let Z := twistedCentralizer θ.toMonoidHom (ι m)
      ∃ a : C ≃ₜ* Z, (∀ j, (a j).val = ι j.val) ∧
        ∀ (μZ : Measure Z) [μZ.IsHaarMeasure] [μZ.IsMulRightInvariant],
        ∃ (νC : Measure C) (q : Measure (LeftQuotient C)),
          MeasurePreserving a νC μZ ∧ IsCentralizerNormalized (MonoidHom.id H) m ν νC q

end Langlands.Endoscopy.Generic
