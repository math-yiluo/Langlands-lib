import Langlands.Endoscopy.LieTrace.OrdinaryBoundsProof
import Langlands.Endoscopy.LieTrace.IntegralOrbitsProof
import Langlands.Endoscopy.LieTrace.SemisimpleRepsProof
import Langlands.Endoscopy.LieTrace.DiagramFibresProof

/-! # Finite fibres and support comparison for ordinary Lie transfer -/

namespace Langlands.Endoscopy.LieTrace
universe u

theorem ordinaryBounds : OrdinaryBoundsStatement.{u} :=
  ordinaryBoundsReduction chartCutoff chartCompactness torusCharts semisimpleReps diagramFibres

end Langlands.Endoscopy.LieTrace
