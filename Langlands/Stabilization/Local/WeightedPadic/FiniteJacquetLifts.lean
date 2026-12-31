import Langlands.Stabilization.Local.WeightedPadic.GradedJacquetInputs
import Langlands.Stabilization.Local.WeightedPadic.CuspidalSeparationInputs

/-! # Finite-length pullback for the graded Jacquet construction -/

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage.Separation
open Generation

universe u

/-- The hypotheses of the graded Jacquet construction also give lifts whose
transposes preserve the finite-length trace spans. -/
def LiftReduction : Prop :=
  CentreInduction.NormalizedTrace.{u} → FiniteCharts.{u} → IrreducibleSpan.{u} →
    TemperedTraceStatement.{u,0} → TwistedDensityStatement → Graded.Realization.{u} →
    Graded.Mackey.{u} → FiniteLifts.{u}

#check LiftReduction

end Langlands.Stabilization.Local.WeightedPadic.TraceImage.Separation
