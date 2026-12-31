import Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassicalGroups

/-! # Connectedness for the two complex split point groups -/

set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open SplitBC

/-- Connectedness in the subgroup topology induced from the complex general linear group. -/
def BCConnectedStatement : Prop :=
  ∀ (b : Family) (n : ℕ), ConnectedSpace (points b n ℂ)

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
