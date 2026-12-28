import Langlands.Stabilization.Local.Weighted.Expansions.WeilRestriction

/-! # The Haar integral of a test over a thickened fibre -/

noncomputable section
open MeasureTheory Topology

namespace Langlands.Stabilization.Local.Weighted.Expansions

/-- Evaluate an ambient integral over a compact open coset in the quotient
when each element of the level admits a right translation preserving the integrand. -/
def CosetIntegralStatement : Prop :=
  ∀ {G H D : Type} [Group G] [Group H] [CommGroup D]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace D]
    [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup D]
    [MeasurableSpace G] [MeasurableSpace H] [MeasurableSpace D]
    [BorelSpace G] [BorelSpace H] [BorelSpace D]
    [SecondCountableTopology G] [SecondCountableTopology H] [SecondCountableTopology D]
    [T2Space G] [T2Space H] [T2Space D]
    [LocallyCompactSpace G] [LocallyCompactSpace H] [LocallyCompactSpace D]
    {dg : Measure G} {dh : Measure H} {μ : Measure D}
    [dg.IsHaarMeasure] [dh.IsHaarMeasure] [dh.IsMulRightInvariant] [μ.IsHaarMeasure]
    {i : G →* H} {q : H →* D},
    IsClosedEmbedding i → Continuous q → q.ker = i.range → Function.Surjective q →
    LevelVolume i q dg dh μ → ∀ (K : OpenSubgroup D), IsCompact (K : Set D) →
    ∀ (t : H) (Φ : H → ℂ), Continuous Φ → HasCompactSupport Φ →
    (∀ h, q h * (q t)⁻¹ ∉ K → Φ h = 0) →
    (∀ x ∈ K, ∃ z : H, q z = x ∧ ∀ h, Φ (h * z) = Φ h) →
    (∫ h, Φ h ∂dh) = (μ.real (K : Set D) : ℂ) * ∫ g, Φ (i g * t) ∂dg

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.CosetIntegralStatement
