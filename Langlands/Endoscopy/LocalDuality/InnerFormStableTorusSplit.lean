import Langlands.Endoscopy.LocalDuality.InnerFormStableTorusSplitStatement

/-! # A stable maximal torus from the inner form -/

namespace Langlands.Endoscopy.LocalDuality

universe u

/-- The inner form `H` defined by `c` and its isomorphism `e : H_K ≅ G_K` satisfy the
hypothesis of `TwistedFormStableTorusStatement`, whose conclusion is that of
`InnerFormStableTorusStatement`. -/
theorem innerFormStableTorusSplit : InnerFormStableTorusSplitStatement.{u} := by
  intro hTwist hTwisted F K _ _ _ _ _ G Z _ _ z hz c hc hdef
  obtain ⟨H, hA, hL, e, he⟩ := hTwist F K G Z z hz c hc hdef
  exact @hTwisted F K _ _ _ _ _ G H _ _ hA hL e c he

end Langlands.Endoscopy.LocalDuality
