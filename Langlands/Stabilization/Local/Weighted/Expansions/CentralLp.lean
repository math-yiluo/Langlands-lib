import Langlands.Stabilization.Local.Weighted.Expansions.Untwisting
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Group.Quotient

/-! # Integrability on the two central quotients -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open MeasureTheory Topology
open scoped ENNReal

universe u

/-- A twist trivial on the centre gives an open embedding on central
quotients. Test membership in Lp by pulling back every left translate. -/
def CentralLpStatement : Prop :=
  ∀ {G H D : Type u} [Group G] [Group H] [CommGroup D]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace D]
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    [T2Space G] [T2Space H] [LocallyCompactSpace G] [LocallyCompactSpace H]
    [SecondCountableTopology G] [SecondCountableTopology H]
    [MeasurableSpace (G ⧸ Subgroup.center G)] [BorelSpace (G ⧸ Subgroup.center G)]
    [MeasurableSpace (H ⧸ Subgroup.center H)] [BorelSpace (H ⧸ Subgroup.center H)]
    {θ : G ≃* G} (A : TwistExtension θ H D), A.Untwists →
    Finite (D ⧸ (Subgroup.center H).map A.q) →
    (∀ g ∈ Subgroup.center G, θ g = g) →
    ∃ b : (G ⧸ Subgroup.center G) →* (H ⧸ Subgroup.center H),
      (∀ g, b (QuotientGroup.mk g) = QuotientGroup.mk (A.i g)) ∧ IsOpenEmbedding b ∧
      (∃ S : Finset H, ∀ y, ∃ t ∈ S, ∃ x, QuotientGroup.mk t * b x = y) ∧
      ∀ (μ : Measure (G ⧸ Subgroup.center G)) [μ.IsHaarMeasure]
        (ν : Measure (H ⧸ Subgroup.center H)) [ν.IsHaarMeasure]
        (f : H ⧸ Subgroup.center H → ℝ) (p : ℝ≥0∞),
        MemLp f p ν ↔ ∀ t : H, MemLp (fun x => f (QuotientGroup.mk t * b x)) p μ

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.CentralLpStatement
