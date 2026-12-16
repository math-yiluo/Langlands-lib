import Langlands.Analysis.Local.QuotientMeasure
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! # Quotient measures for conjugate subgroups -/

namespace Langlands.QuotientIntegration

open MeasureTheory

universe u

/-- Left translation carries compatible measures to the corresponding measures
for a conjugate subgroup when the subgroup measure is transported by conjugation. -/
def ConjugateMeasureStatement : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (H J : Subgroup G), IsClosed (J : Set G) →
    ∀ [MeasurableSpace H] [BorelSpace H] [MeasurableSpace J] [BorelSpace J]
      [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
      [MeasurableSpace (LeftQuotient J)] [BorelSpace (LeftQuotient J)]
      (r : G) (e : H ≃ₜ* J), (∀ a : H, (e a).val = r * a.val * r⁻¹) →
      ∀ (dg : Measure G) [dg.IsMulLeftInvariant]
        (dt : Measure H) [dt.IsMulRightInvariant]
        (dt' : Measure J) [dt'.IsHaarMeasure] [dt'.IsMulRightInvariant],
        MeasurePreserving e dt dt' →
        ∀ ν : Measure (LeftQuotient H), IsCompatible H dg dt ν →
        ∃ q : LeftQuotient H ≃ₜ LeftQuotient J,
          (∀ g : G, q (Quotient.mk _ g) = Quotient.mk _ (r * g)) ∧
          IsCompatible J dg dt' (Measure.map q ν) ∧
          ∀ ν' : Measure (LeftQuotient J), IsCompatible J dg dt' ν' →
            MeasurePreserving q ν ν'

end Langlands.QuotientIntegration
