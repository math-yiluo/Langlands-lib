import Langlands.Stabilization.Local.WeightedReal.RationalCircle
import Langlands.Stabilization.Local.WeightedReal.ChamberCircle
import Langlands.Stabilization.Local.WeightedReal.ContinuedWeight

/-! # Continued weights from rational normalized operators on a line -/

noncomputable section

open Metric Langlands.GMFamily Langlands.TraceFormula.Ordinary.WeightedCharacter
open TraceChambers OperatorNormalization BanachWeight

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w

/-- Control the regularized scalar factors at the complex half shifts on a disk. -/
def HasHalfShiftBound {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (a : Submodule ℝ E) (A : Finset E) (r s : E → ℂ → ℂ)
    (x ξ : StrongDual ℝ a) (δ : ℝ) : Prop :=
  ∀ α ∈ A, ∀ z ∈ closedBall (0 : ℂ) δ,
    let v := restrictedRoot a α
    let y := axis (x v) + z * axis (ξ v) / 2
    let q := axisRatio (r α) (s α)
    AnalyticAt ℂ q y ∧ ‖q y‖ ≤ 2

/-- On a real line in the imaginary dual, require a rational presentation
with controlled reciprocal distances of the denominator roots from zero. -/
def HasRationalRay {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (N : X → H ≃ₗᵢ[ℂ] K) (x ξ : X) (L : ℝ) : Prop :=
  ∃ (n : ℕ) (p : Fin n → ℂ),
    HasAxisDenominator (fun t => (N (x + t • ξ)).toLinearIsometry.toContinuousLinearMap) p ∧
    2 * (∑ i, ‖p i‖⁻¹) ≤ L

/-- Scalar half-shift control is automatic on compact sets for a sufficiently
small disk. At any base point, the same control and rational normalized operators
give a bound with exponent the relative dimension. -/
def RationalWeightStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    ∀ A : Finset E, A ⊆ R → (∀ α ∈ A, restrictedRoot a α ≠ 0) →
    ∀ r s : E → ℂ → ℂ, (∀ α ∈ A, IsOppositePair (r α) (s α)) →
    ∀ ξ : StrongDual ℝ a, ξ ∈ regular R a →
    (∀ X : Set (StrongDual ℝ a), IsCompact X → ∃ B : ℝ, 0 < B ∧
      ∀ x ∈ X, ∀ L : ℝ, B ≤ L → HasHalfShiftBound a A r s x ξ L⁻¹) ∧
    ∀ (x : StrongDual ℝ a) (L : ℝ), 0 < L → HasHalfShiftBound a A r s x ξ L⁻¹ →
    ∀ {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
      {K : Finset E → Type w} [∀ S, NormedAddCommGroup (K S)] [∀ S, InnerProductSpace ℂ (K S)]
      (N : ∀ S, StrongDual ℝ a → H ≃ₗᵢ[ℂ] K S), RankOneTransitions R a N →
      (∀ S ∈ parabolics R a, ∀ z, AnalyticOnNhd ℝ (fun y => N S y z) Set.univ) →
      (∀ S ∈ parabolics R a, HasRationalRay (N S) x ξ L) →
      let d := Module.finrank ℝ (relativeSpace R a)
      ‖continuedWeight R a A r s N x‖ ≤
        (∑ S ∈ parabolics R a, ‖(theta a S ξ)⁻¹‖ * (2 ^ A.card * Real.exp 2)) * L ^ d

end Langlands.Stabilization.Local.WeightedReal
