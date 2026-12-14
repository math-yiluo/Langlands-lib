import Langlands.Representation.RealReductive.InnerType
import Mathlib.Algebra.Lie.Sl2

set_option autoImplicit false

namespace Langlands.RealReductive

universe u

/-- The two rank-one changes of positive root, written in the adjoint
representation. In the second change only the reciprocal parameter is needed
in the left multiplier. -/
def Sl2RootSwitchStatement (L : Type u) [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] : Prop :=
  ∀ H E F : L, IsSl2Triple H E F →
    let x := fun t : ℂ => expAd L (t • E)
    let w := x (-1) * expAd L F * x (-1)
    ∀ s : ℂ,
      x s E = E ∧ x s H = H - (s * 2) • E ∧ x s F = F + s • H - s ^ 2 • E ∧
      x (-s) (x s F) = F ∧
      (s ≠ 0 → (x s⁻¹ * w) (x s F) = s ^ 2 • F) ∧
      ∀ (Y : L) (a : ℂ), ⁅Y, E⁆ = a • E → ⁅Y, F⁆ = -(a • F) →
        x s Y = Y - (s * a) • E ∧ x (-s) (x s Y) = Y ∧
        (s ≠ 0 → (x s⁻¹ * w) (x s Y) = Y + (s * a) • F)

end Langlands.RealReductive
