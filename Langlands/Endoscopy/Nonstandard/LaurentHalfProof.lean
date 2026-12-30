import Langlands.Endoscopy.Nonstandard.LaurentHalfReductionProof
import Langlands.Endoscopy.Nonstandard.LaurentPinnedProof
import Langlands.Endoscopy.Nonstandard.LaurentCameralProof

/-! # One side of the Laurent comparison with prescribed measures -/

namespace Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures

/-- The full Levi family, cameral torus and orbital integral comparison for a
single datum over a Laurent field, allowing all compatible choices of measures. -/
theorem laurentHalf : LaurentHalfStatement :=
  laurentHalfReduction laurentPinned laurentCameral

end Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures
