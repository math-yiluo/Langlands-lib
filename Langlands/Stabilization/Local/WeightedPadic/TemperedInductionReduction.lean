import Langlands.Stabilization.Local.WeightedPadic.TemperedTraceInputs
import Langlands.Stabilization.Local.CentreInduction
import Langlands.Representation.Exponents.NormalizedExponentAnalyticTemperedStatement

/-! # Reduction of tempered twisted induction to exponent comparison and the trace identity -/

universe u

namespace Langlands.Stabilization.Local.WeightedPadic.TraceCriterion

/-- At parameter zero the compact picture yields a twisted tempered representation
provided the exponent criterion agrees with analytic temperedness. The normalized
trace formula then gives induction on compact tests. -/
def InductionReduction : Prop :=
  Aubert.General.RepresentedParabolic.NormalizedExponentAnalyticTemperedStatement.{u} →
  CentreInduction.NormalizedTrace.{u} → Induction.{u}

#check InductionReduction

end Langlands.Stabilization.Local.WeightedPadic.TraceCriterion
