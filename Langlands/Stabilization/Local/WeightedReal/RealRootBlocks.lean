import Langlands.Stabilization.Local.WeightedReal.RootComparison
import Mathlib.LinearAlgebra.Determinant

/-! # Perturbing endomorphisms along a split torus -/

open Filter
open scoped RealInnerProductSpace Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- On a spanning family of invariant subspaces, suppose the variation from zero
is given by exponential root characters. Then the determinant varies continuously
and the displacement is invertible near zero off the root walls. -/
def RealRootBlocksStatement {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (T : Finset E)
    (W : ↥T → Submodule ℝ V) (A : E → Module.End ℝ V) : Prop :=
  (⨆ β, W β) = ⊤ →
  (∀ β x, x ∈ W β → A 0 x ∈ W β) →
  (∀ β x, x ∈ W β → ∀ H, A H x = Real.exp ⟪β.val, H⟫ • A 0 x) →
  Continuous (fun H => (A H).det) ∧
  ∀ᶠ H in 𝓝[regularHeights T] (0 : E), (LinearMap.id - A H).det ≠ 0

#check RealRootBlocksStatement

end Langlands.Stabilization.Local.WeightedReal
