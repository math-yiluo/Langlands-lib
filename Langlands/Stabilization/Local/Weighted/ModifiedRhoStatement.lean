import Langlands.Stabilization.Local.Weighted.ModifiedRho

/-! # Finite recursion for the modified coefficients on the split centre -/

noncomputable section
open Classical

universe u

namespace Langlands.Stabilization.Local.Weighted

/-- All roots of the form `nβ` for a strictly positive integer `n`. -/
def positiveMultiples {E : Type u} [NormedAddCommGroup E] (roots : Finset E) (β : E) : Finset E :=
  roots.filter fun γ => ∃ n : ℕ, 0 < n ∧ γ = n • β

/-- Finite inversion and locality on the split centre in MW II.1.4. -/
def SplitRhoLaws : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (roots : Finset E) (c : E → E), 0 ∉ roots →
    let ρ := splitRho roots c
    (∀ k : ℕ, roots.card ≤ k → splitRhoAux roots c k = ρ) ∧
    (∀ β, β ∉ roots → ρ β = 0) ∧
    (∀ β ∈ roots, ρ β = c β - ∑ γ ∈ higherMultiples roots β, ρ γ) ∧
    (∀ β ∈ roots, ∑ γ ∈ positiveMultiples roots β, ρ γ = c β) ∧
    (∀ f : E → E, (∀ β ∈ roots, ∑ γ ∈ positiveMultiples roots β, f γ = c β) →
      ∀ β ∈ roots, f β = ρ β) ∧
    ((∀ β ∈ roots, ∃ t : ℝ, c β = t • β) → ∀ β, ∃ t : ℝ, ρ β = t • β) ∧
    (∀ (roots' : Finset E) (c' : E → E), 0 ∉ roots' → ∀ β ∈ roots,
      positiveMultiples roots β = positiveMultiples roots' β →
      (∀ γ ∈ positiveMultiples roots β, c γ = c' γ) → ρ β = splitRho roots' c' β)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.SplitRhoLaws
