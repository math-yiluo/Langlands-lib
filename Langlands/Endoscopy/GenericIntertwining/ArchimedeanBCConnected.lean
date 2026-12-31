import Langlands.Endoscopy.GenericIntertwining.ArchimedeanBCConnectedStatement
import Langlands.Endoscopy.GenericIntertwining.ComplexClassicalConnected

/-! # Connectedness for the split complex symplectic and odd special orthogonal groups -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

/-- Connectedness includes the two rank-zero models. -/
theorem bcConnected : BCConnectedStatement :=
  fun b n => ComplexClassical.bc_connectedSpace b n

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
