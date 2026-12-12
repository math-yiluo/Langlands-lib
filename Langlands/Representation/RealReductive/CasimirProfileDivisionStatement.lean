import Langlands.Representation.RealReductive.CasimirMultiplier

/-! # Division of a Casimir multiplier at a transform zero -/

namespace Langlands.RealReductive

set_option autoImplicit false

/-- A Casimir multiplier whose transform vanishes at `w` is divisible by `z ↦ z - w`,
with a smooth even profile of the same radius for the quotient transform. -/
def CasimirProfileDivisionStatement : Prop :=
  ∀ (α : CasimirMultiplier) (w : ℂ), α.transform w = 0 →
    ∃ β : CasimirMultiplier, β.radius = α.radius ∧
      ∀ z : ℂ, α.transform z = (z - w) * β.transform z

end Langlands.RealReductive
