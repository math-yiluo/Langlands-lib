import Langlands.Endoscopy.TorusLLC.Statement
import Langlands.Endoscopy.TorusLLC.NonarchReciprocity
import Langlands.Endoscopy.TorusLLC.ArchimedeanReciprocityProof
import Langlands.Endoscopy.TorusLLC.NonarchProof
import Langlands.Endoscopy.TorusLLC.RealLLC
import Langlands.Endoscopy.TorusLLC.ComplexProof

namespace Langlands.Endoscopy.TorusLLC

/-- The normalized local Langlands correspondence for tori over characteristic-zero
local fields, together with the reciprocity laws for the three Weil projections. -/
theorem torusLLC : TorusLLCStatement :=
  ⟨nonarchReciprocity, archimedeanReciprocity, nonarchTorusLLC, realTorusLLC, complexTorusLLC⟩

end Langlands.Endoscopy.TorusLLC
