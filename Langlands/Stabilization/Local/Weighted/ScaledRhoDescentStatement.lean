import Langlands.Stabilization.Local.Weighted.ScaledRho
import Langlands.Stabilization.Local.Weighted.ModifiedRhoStatement

/-! # Passage from ordinary to scaled descent of the coefficients -/

open Classical Langlands.GMFamily

universe u

namespace Langlands.Stabilization.Local.Weighted

/-- Equality on positive rational rays, as in MW II.1.8(8). -/
def EqualRaySums {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T U : Finset E) (ρ τ : E → E) : Prop :=
  ∀ β ∈ T ∪ U, ∑ γ ∈ rationalRay T β, ρ γ = ∑ γ ∈ rationalRay U β, τ γ

/-- Projection preserves ray sums. Applying this inside each integral selection,
with ordinary descent for the induced orbit there, gives MW II.1.8(10) and (9). -/
def ScaledRhoDescent : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (a : Submodule ℝ E) (T : Finset E) (ρ : E → E),
    let T' := (restrictedRoots a T).erase 0
    let r := projectedRho a T ρ
    (∀ (U : Finset E) (τ : E → E), EqualRaySums T U ρ τ →
      EqualRaySums T' ((restrictedRoots a U).erase 0) r (projectedRho a U τ)) ∧
    ∀ ρ' : a → a,
      (∀ α ∈ T',
        let S := T.filter fun β => ∃ n : ℤ, restrictedRoot a β = n • α
        let S' := (restrictedRoots a S).erase 0
        ∃ (U : Finset E) (τ : E → E) (τ' : a → a),
          let U' := (restrictedRoots a U).erase 0
          EqualRaySums S U ρ τ ∧ EqualRaySums S' U' ρ' τ' ∧
          ∀ δ ∈ U', τ' δ = projectedRho a U τ δ) →
      (∀ α ∈ T', ∑ δ ∈ positiveMultiples T' α, ρ' δ =
        ∑ δ ∈ positiveMultiples T' α, r δ) ∧
      ∀ α ∈ T', ρ' α = r α

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.ScaledRhoDescent
