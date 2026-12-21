import Langlands.Stabilization.Local.Weighted.ModifiedRhoStatement

/-! # Regrouping projected coefficients along positive root multiples -/

open Classical Langlands.GMFamily

universe u

namespace Langlands.Stabilization.Local.Weighted

/-- The positive integer multiples of roots in `indiv` partition `roots`. -/
def IndivisibleSystem {E : Type u} [NormedAddCommGroup E] (roots indiv : Finset E) : Prop :=
  0 ∉ roots ∧ indiv ⊆ roots ∧
  ∀ γ ∈ roots, ∃! β : E, β ∈ indiv ∧ γ ∈ positiveMultiples roots β

/-- Finite projection, transitivity and the sum over each set of positive multiples
from the proofs of MW II.1.4(2) and II.1.5. -/
def RhoProjectionLaws : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (a : Submodule ℝ E) (roots indiv : Finset E) (T I : Finset a) (ρ c : E → E),
    IndivisibleSystem roots indiv → IndivisibleSystem T I →
    (∀ β ∈ roots, restrictedRoot a β ≠ 0 → restrictedRoot a β ∈ T) →
    let r := projectedRho a roots ρ
    let r₀ := projectedRho a indiv c
    ((∀ β ∈ roots, ∃ t : ℝ, ρ β = t • β) → ∀ α : a, ∃ t : ℝ, r α = t • α) ∧
    (∀ (b : Submodule ℝ E), b ≤ a → ∀ α : b, α ≠ 0 →
      projectedRho b roots ρ α =
        ∑ δ ∈ T with restrictedRoot b δ.val = α, restrictedRoot b (r δ).val) ∧
    ((∀ β ∈ indiv, ∑ γ ∈ positiveMultiples roots β, ρ γ = c β) →
      ∀ α ∈ I, ∑ δ ∈ positiveMultiples T α, (r δ - r₀ δ) = 0)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.RhoProjectionLaws
