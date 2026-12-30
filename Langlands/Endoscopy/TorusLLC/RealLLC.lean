import Langlands.Endoscopy.TorusLLC.Statement
import Langlands.Endoscopy.TorusLLC.Real

/-! # The local Langlands correspondence for real tori -/

namespace Langlands.Endoscopy.TorusLLC

/-- There is exactly one correspondence for real tori normalized by `realReciprocity`. -/
theorem realTorusLLC : RealTorusLLCStatement :=
  ⟨realFamily.correspondence, realFamily.normalized, realFamily.unique⟩

end Langlands.Endoscopy.TorusLLC
