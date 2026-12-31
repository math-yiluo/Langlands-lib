import Langlands.Endoscopy.SimultaneousTransfer.Centralizer

/-! # Restriction of a unit orbital integral to a closed subgroup -/

noncomputable section
open MeasureTheory Topology

namespace Langlands.Endoscopy.Transfer.UnitLemma

open QuotientIntegration SimultaneousTransfer
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v

/-- The analytic calculation of Waldspurger §5.4 after (4), stated for
an arbitrary closed embedding with compatible stabilizer measures. -/
def StableUnitIntegralStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {D : Type v} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [T2Space D] [LocallyCompactSpace D] [SecondCountableTopology D]
    [MeasurableSpace D] [BorelSpace D]
    (i : D →* G), IsClosedEmbedding i →
    ∀ (dg : Measure G) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
      (dd : Measure D) [dd.IsHaarMeasure] [dd.IsMulRightInvariant]
      (Z : Subgroup G) (T : Subgroup D) (m : OrbitMeasure dg Z) (n : OrbitMeasure dd T)
      (t : T ≃ₜ* Z), (∀ a : T, (t a).val = i a.val) → MeasurePreserving t n.dh m.dh →
      ∀ K : OpenSubgroup G, IsCompact (K : Set G) → dg.real K = 1 →
        dd.real {a | i a ∈ K} = 1 →
        ∀ (f : LeftQuotient Z → ℂ) (l : LeftQuotient T → ℂ),
        (∀ x : G, ∀ k ∈ K, f (leftQuotientMap Z (x * k)) = f (leftQuotientMap Z x)) →
        (∀ x : G, f (leftQuotientMap Z x) ≠ 0 → ∃ a : D, ∃ k ∈ K, x = i a * k) →
        (∀ a : D, f (leftQuotientMap Z (i a)) = l (leftQuotientMap T a)) →
        (Integrable f m.ν ↔ Integrable l n.ν) ∧ (∫ q, f q ∂m.ν) = ∫ q, l q ∂n.ν

end Langlands.Endoscopy.Transfer.UnitLemma
