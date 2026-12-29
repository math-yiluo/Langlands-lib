import Langlands.Endoscopy.TorusLLC.Statement
import Langlands.Endoscopy.TorusLLC.Complex

/-! # Existence and uniqueness of the normalized correspondence for complex tori -/

namespace Langlands.Endoscopy.TorusLLC

/-- The local Langlands correspondence for complex tori with identity reciprocity. -/
theorem complexTorusLLC : ComplexTorusLLCStatement :=
  ⟨complexFamily.correspondence, complexFamily.normalized, complexFamily.unique⟩

end Langlands.Endoscopy.TorusLLC
