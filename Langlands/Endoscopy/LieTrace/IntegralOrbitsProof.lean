import Langlands.Endoscopy.LieTrace.ChartCompactnessProof
import Langlands.Endoscopy.LieTrace.ChartCutoffProof
import Langlands.Endoscopy.LieTrace.TorusChartsProof

/-! # Compact representatives of stable classes of integral toral elements -/

namespace Langlands.Endoscopy.LieTrace
universe u

theorem chartCompactness : ChartCompactnessStatement.{u} :=
  chartCompactnessReduction chartCutoff torusCharts

end Langlands.Endoscopy.LieTrace
