import Langlands.Stabilization.Local.WeightedPadic.CompositeRadical
import Langlands.Stabilization.Local.WeightedPadic.IntertwiningHeight

/-! # The radical quotient in induction by stages -/

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer StandardChart QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

/-- Refinement by a fixed inner chart preserves the radical quotient and
transports its invariant measure up to a positive scalar. -/
def StageRadicalQuotientStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M N : SourceSpace F}
    {L L' : SourceLevi X M} {P P' : SourceLevi X N} {Q : SourceLevi M N},
    CommonLevi L L' → CommonLevi P P' → SameComposite P L Q → SameComposite P' L' Q →
    RadicalProduct P L Q → RadicalProduct P' L' Q →
    ∀ (m : RadicalMeasure L L') (m' : RadicalMeasure P P'),
      ∃ j : RadQuotient L L' ≃ₜ RadQuotient P P',
        (∀ u : L'.L.chart.U, ∃ v : P'.L.chart.U, v.val = u.val ∧
          j (leftQuotientMap _ u) = leftQuotientMap _ v) ∧
        ∃ c : ℝ, 0 < c ∧ m.ν.map j = ENNReal.ofReal c • m'.ν

#check StageRadicalQuotientStatement

end Langlands.Stabilization.Local.WeightedPadic
