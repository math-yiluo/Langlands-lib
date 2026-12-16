import Langlands.Endoscopy.Weighted.LogGerm
import Langlands.Endoscopy.Weighted.UnitPowerNormProof
import Langlands.Endoscopy.Weighted.LogPullbackProof
import Langlands.Endoscopy.Weighted.LogGerm.ErrorPullbackProof
import Langlands.Endoscopy.Weighted.ConstantExtractionProof

/-! # Transfer of logarithmic germs on split tori -/

namespace Langlands.Endoscopy.Weighted.LogGerm

universe u

/-- The unit power identities, logarithmic and error pullbacks, and constant extraction. -/
theorem logGermTransfer : LogGermTransferStatement.{u} :=
  ⟨unitPowerNorm, logPullback, errorPullback, constantExtraction⟩

end Langlands.Endoscopy.Weighted.LogGerm
