import Langlands.Endoscopy.LieTrace.ConicGermReductionProof
import Langlands.Endoscopy.LieTrace.ConicHoweProof
import Langlands.Endoscopy.LieTrace.ConicDescentProof
import Langlands.Endoscopy.LieTrace.ConeExtensionProof

namespace Langlands.Endoscopy.LieTrace

/-- Local inner symmetry and conic Fourier vanishing give an integrable density near zero. -/
theorem conicGermDensity : ConicGermDensityStatement :=
  conicGermReduction conicHowe conicDescent coneExtension

end Langlands.Endoscopy.LieTrace
