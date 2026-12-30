import Langlands.Endoscopy.LieKernel.NonstandardChangeComparison
import Langlands.Endoscopy.LieKernel.ChangeProof
import Langlands.Endoscopy.LieKernel.WeilRootChangeProof

/-! # Invariance of the comparison for a nonstandard triple -/

namespace Langlands.Endoscopy.LieKernel

/-- Invariance under a change of compatible Fourier data, including equality of
the variations of Weil index as soon as one corresponding pair exists. -/
theorem nonstandardChange : NonstandardChangeStatement :=
  NonstandardChangeComparison.nonstandardChange_of weilRootChange kernelChange

end Langlands.Endoscopy.LieKernel
