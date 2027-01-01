import Langlands.Stabilization.Local.WeightedReal.DerivativeWeight
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # A pairing integral criterion for derivatives of normalized operators -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace ContDiff

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w y z

/-- Estimate the derivatives of a normalized block by a regularized inverse factor,
a pointwise bound for the regularized coefficient derivatives and a decay estimate
for the test coefficient. The identity of pairings can omit the center of the line. -/
def CoefficientRayStatement : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (N : X → H ≃ₗᵢ[ℂ] K) (x ξ : X) (d : ℕ),
    (∀ v, ContDiff ℝ ∞ (fun t : ℝ => N (x + t • ξ) v)) →
    ∀ {Y : Type y} [MeasurableSpace Y] (μ : Measure Y)
      {V : Type z} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      (P : K → Y → V) (U : H → Y → ℝ → V) (a : ℝ → ℂ),
      (∀ v m, ContDiff ℝ ∞ (U v m)) → ContDiff ℝ ∞ a →
      (∀ w, AEStronglyMeasurable (P w) μ) →
      (∀ v t, ∀ j ≤ d, AEStronglyMeasurable (fun m => iteratedDeriv j (U v m) t) μ) →
      (∀ v w, ∀ᶠ t : ℝ in 𝓝[≠] 0, ⟪w, N (x + t • ξ) v⟫_ℂ =
        ∫ m, a t * ⟪P w m, U v m t⟫_ℂ ∂μ) →
      ∀ (I : Set ℝ), IsOpen I → 0 ∈ I →
      ∀ (A : ℝ) (p q : Y → ℝ), 0 ≤ A → (∀ m, 0 ≤ p m) → (∀ m, 0 ≤ q m) →
        Integrable (fun m => p m * q m) μ →
        (∀ t ∈ I, ∀ j ≤ d, ‖iteratedDeriv j a t‖ ≤ A) →
        (∀ w m, ‖P w m‖ ≤ p m * ‖w‖) →
        (∀ v m, ∀ t ∈ I, ∀ j ≤ d, ‖iteratedDeriv j (U v m) t‖ ≤ q m * ‖v‖) →
        HasRayDerivativeBound N x ξ d (2 ^ d * A * ∫ m, p m * q m ∂μ)

end Langlands.Stabilization.Local.WeightedReal
