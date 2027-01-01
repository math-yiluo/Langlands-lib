import Langlands.Stabilization.Local.WeightedReal.RealWallDivision
import Mathlib.LinearAlgebra.Determinant

/-! # Smooth units and linear root factors for a displacement determinant -/

open Filter
open scoped RealInnerProductSpace Topology ContDiff

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- A determinant arising from a spanning family of invariant weight spaces
is a product of linear root forms and a smooth unit near zero. -/
def RealRootDeterminantStatement {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (T : Finset E)
    (W : ↥T → Submodule ℝ V) (A : E → Module.End ℝ V) : Prop :=
  (⨆ β, W β) = ⊤ →
  (∀ β x, x ∈ W β → A 0 x ∈ W β) →
  (∀ β x, x ∈ W β → ∀ H, A H x = Real.exp ⟪β.val, H⟫ • A 0 x) →
  (∀ (x : V) (f : V →ₗ[ℝ] ℝ), ContDiff ℝ ∞ (fun H => f (A H x))) ∧
  ∃ (l : List E) (u v : E → ℝ), (∀ α ∈ l, α ∈ T) ∧ ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ v ∧
    (∀ H, (LinearMap.id - A H).det = wallProduct l H * u H) ∧
    ∀ᶠ H in 𝓝 (0 : E), u H * v H = 1

#check RealRootDeterminantStatement

end Langlands.Stabilization.Local.WeightedReal
