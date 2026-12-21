import Langlands.Stabilization.Local.Weighted.RhoProjectionStatement

/-! # Indivisible restricted roots and the intervals on their rays -/

open Classical Langlands.GMFamily
open scoped RealInnerProductSpace

universe u

namespace Langlands.Stabilization.Local.Weighted

/-- Roots not divisible by an integer larger than one in the given root set. -/
noncomputable def indivisibleRoots {V : Type u} [NormedAddCommGroup V] (T : Finset V) : Finset V :=
  T.filter fun α => ¬ ∃ β ∈ T, α ∈ higherMultiples T β

/-- The interval of roots on a positive ray, including the rank-one assertion of
MW II.1.8(4) on the Levi flat of a maximal proper Levi. -/
def RootIntervals : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    let T := (restrictedRoots a R).erase 0
    let I := indivisibleRoots T
    (∀ α ∈ T, ∀ β ∈ T, α ≠ β → 0 < ⟪α, β⟫ → α - β ∈ T) ∧
    IndivisibleSystem T I ∧
    (∀ β ∈ I, ∃! N : ℕ, 0 < N ∧ ∀ γ : a,
      (γ ∈ T ∧ ∃ t : ℝ, 0 < t ∧ γ = t • β) ↔ (∃ n : ℕ, 0 < n ∧ n ≤ N ∧ γ = n • β)) ∧
    (Module.finrank ℝ a = Module.finrank ℝ (centralSpace R) + 1 →
      ∃ β ∈ I, I = {β, -β} ∧ ∃! N : ℕ, 0 < N ∧ ∀ γ : a,
        γ ∈ T ↔ ∃ n : ℕ, 0 < n ∧ n ≤ N ∧ (γ = n • β ∨ γ = -(n • β)))

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.RootIntervals
