import Langlands.Endoscopy.SimultaneousTransfer.RegularDetection
import Langlands.Endoscopy.SimultaneousTransfer.NormDensity
import Langlands.Endoscopy.SimultaneousTransfer.NormDensityProof

namespace Langlands.Endoscopy.SimultaneousTransfer

universe u

/-- The common matching rows are dense on the strongly regular auxiliary Levi. -/
theorem commonDensity : CommonDensityStatement.{u} :=
  NormDensityStatement.common normDensity

end Langlands.Endoscopy.SimultaneousTransfer
