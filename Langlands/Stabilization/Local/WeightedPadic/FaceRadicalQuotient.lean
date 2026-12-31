import Langlands.Stabilization.Local.WeightedPadic.CompositeRadical
import Langlands.Stabilization.Local.WeightedPadic.IntertwiningHeight

/-! # The radical quotient for changes inside a fixed Levi -/

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer StandardChart QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

/-- Projection along the common outer radical identifies the two left quotients
and takes the composite quotient measure to a positive multiple of the inner one. -/
def FaceRadicalQuotientStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {X M N : SourceSpace F}
    {L : SourceLevi X M} {P P' : SourceLevi X N} {Q Q' : SourceLevi M N},
    SameComposite P L Q → SameComposite P' L Q' →
    RadicalProduct P L Q → RadicalProduct P' L Q' →
    ∀ (m : RadicalMeasure P P') (n : RadicalMeasure Q Q'),
      ∃ j : RadQuotient P P' ≃ₜ RadQuotient Q Q',
        (∀ v : Q'.L.chart.U, ∃ w : P'.L.chart.U, w.val = L.L.chart.i v.val ∧
          j (leftQuotientMap _ w) = leftQuotientMap _ v) ∧
        ∃ c : ℝ, 0 < c ∧ m.ν.map j = ENNReal.ofReal c • n.ν

#check FaceRadicalQuotientStatement

end Langlands.Stabilization.Local.WeightedPadic
