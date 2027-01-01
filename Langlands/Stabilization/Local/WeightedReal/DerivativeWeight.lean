import Langlands.Stabilization.Local.WeightedReal.RationalWeight

/-! # Growth of continued weights from finitely many derivatives -/

noncomputable section

open Langlands.GMFamily Langlands.TraceFormula.Ordinary.WeightedCharacter
open TraceChambers OperatorNormalization BanachWeight

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w

/-- Uniform bound on the directional derivatives through order `d`, tested on vectors. -/
def HasRayDerivativeBound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (N : X → H ≃ₗᵢ[ℂ] K) (x ξ : X) (d : ℕ) (M : ℝ) : Prop :=
  ∀ v : H, ∀ j ≤ d, ‖iteratedDeriv j (fun t : ℝ => N (x + t • ξ) v) 0‖ ≤ M * ‖v‖

/-- In relative dimension `d` it suffices to bound derivatives up to `d` along
one regular direction and to control the scalar half shifts on a disk. -/
def DerivativeWeightStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    ∀ A : Finset E, A ⊆ R → (∀ α ∈ A, restrictedRoot a α ≠ 0) →
    ∀ r s : E → ℂ → ℂ, (∀ α ∈ A, IsOppositePair (r α) (s α)) →
    ∀ ξ : StrongDual ℝ a, ξ ∈ regular R a →
    ∀ (x : StrongDual ℝ a) (L M : ℝ), 1 ≤ L → 0 ≤ M → HasHalfShiftBound a A r s x ξ L⁻¹ →
    ∀ {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
      {K : Finset E → Type w} [∀ S, NormedAddCommGroup (K S)] [∀ S, InnerProductSpace ℂ (K S)]
      (N : ∀ S, StrongDual ℝ a → H ≃ₗᵢ[ℂ] K S), RankOneTransitions R a N →
      (∀ S ∈ parabolics R a, ∀ v, AnalyticOnNhd ℝ (fun y => N S y v) Set.univ) →
      let d := Module.finrank ℝ (relativeSpace R a)
      (∀ S ∈ parabolics R a, HasRayDerivativeBound (N S) x ξ d M) →
      ‖continuedWeight R a A r s N x‖ ≤
        (∑ S ∈ parabolics R a, ‖(theta a S ξ)⁻¹‖ * (2 ^ A.card * ((d : ℝ) + 1))) * L ^ d * M

end Langlands.Stabilization.Local.WeightedReal
