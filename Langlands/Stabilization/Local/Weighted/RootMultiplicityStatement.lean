import Langlands.Stabilization.Local.Weighted.RootIntervalsStatement
import Langlands.Stabilization.Local.Weighted.ScaledRho

/-! # The bound of six on ordinary restricted root strings -/

open Classical Langlands.GMFamily

universe u

namespace Langlands.Stabilization.Local.Weighted

/-- MW II.1.9, the bound used for (7), including the common generator
needed to compare the two systems of roots in (8) and (9). -/
def RootMultiplicityLaws : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    let U := (restrictedRoots a R).erase 0
    (∀ β ∈ U, ∀ n : ℕ, n • β ∈ U → n ≤ 6) ∧
    (∀ β ∈ indivisibleRoots U, (7 : ℕ) • β ∉ U) ∧
    (∀ β ∈ U, ∃ δ ∈ U, ∀ γ ∈ rationalRay U β,
      ∃ n : ℕ, 0 < n ∧ n ≤ 6 ∧ γ = n • δ)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.RootMultiplicityLaws
