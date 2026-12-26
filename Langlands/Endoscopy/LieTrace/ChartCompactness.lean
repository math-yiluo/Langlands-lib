import Langlands.Endoscopy.LieTrace.OrdinaryBounds

/-! # From invariant clopen cutoffs to compactness modulo rational conjugacy -/

namespace Langlands.Endoscopy.LieTrace

universe u

/-- Recognition of integrality on torus charts, together with existence of charts
for geometrically toral elements, gives compact representatives up to conjugacy. -/
def ChartCompactnessReductionStatement : Prop :=
  ChartCutoffStatement.{u} → TorusChartsStatement.{u} → ChartCompactnessStatement.{u}

end Langlands.Endoscopy.LieTrace
