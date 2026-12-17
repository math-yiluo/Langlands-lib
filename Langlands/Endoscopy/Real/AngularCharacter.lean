import Mathlib.Analysis.Complex.Basic

noncomputable section

namespace Langlands.Endoscopy.Real

/-- The angular character `z ↦ (z / |z|) ^ m` of `ℂˣ`. -/
def angularCharacter (m : ℤ) (z : ℂˣ) : ℂ :=
  ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) ^ m

end Langlands.Endoscopy.Real
