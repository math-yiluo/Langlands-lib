import Langlands.Endoscopy.GenericIntertwining.ArchimedeanForms

/-! # Connectedness of the complex special orthogonal group -/

set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

/-- Connectedness in the subgroup topology from the general linear group. -/
def SpecialConnectedStatement : Prop :=
  ∀ (n : ℕ) (J : GeneralLinear n ℂ), J.val.IsSymm → ConnectedSpace (special J)

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
