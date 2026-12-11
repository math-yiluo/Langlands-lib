import Langlands.Representation.RealReductive.CasimirMultiplier

/-! # Finite interpolation of Casimir multipliers -/

set_option autoImplicit false

namespace Langlands.RealReductive

/-- If every point of a finite set admits a normalized Casimir multiplier of radius at most
`r`, then one Casimir multiplier of radius `r` is normalized at every point of the set. -/
def CasimirMultiplierInterpolationStatement : Prop :=
  ∀ (S : Finset ℂ) (r : ℝ), 0 ≤ r →
    (∀ c ∈ S, ∃ α : CasimirMultiplier, α.radius ≤ r ∧ α.transform c = 1) →
    ∃ α : CasimirMultiplier, α.radius = r ∧ ∀ c ∈ S, α.transform c = 1

end Langlands.RealReductive
