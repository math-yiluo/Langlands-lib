import Langlands.Stabilization.Local.WeightedReal.AlmostCompact
import Langlands.Stabilization.Local.WeightedReal.HeightFourier
import Mathlib.Analysis.LocallyConvex.Barrelled

/-! # Uniform spectral seminorms on smooth tests -/

noncomputable section

open MeasureTheory Langlands.Analysis
open scoped ContDiff Manifold NNReal

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- Pointwise rapid estimates for continuous distributions suffice for
uniform continuous seminorm bounds and continuous height coefficients. -/
def SpectralBoundsStatement
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Type*) [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (A : Type*) [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A] (ι : Type*) : Prop :=
  letI := testTopology E M
  let T := ManifoldTestFunction 𝓘(ℝ, E) M
  BarrelledSpace ℂ T ∧
  ∀ (m : ι → ℝ≥0) (J : ι → A → T →ₗ[ℂ] ℂ),
    (∀ τ v, Continuous (J τ v)) → (∀ τ f, Continuous (fun v => J τ v f)) →
    (∀ (N : ℕ) (f : T), ∃ C : ℝ, ∀ τ v,
      ‖J τ v f‖ * (1 + (m τ : ℝ)) ^ N * (1 + ‖v‖) ^ N ≤ C) →
    let F := fun τ f v => J τ v f
    (∀ N : ℕ, ∃ α : Seminorm ℂ T, Continuous α ∧ ∀ τ f v,
      ‖F τ f v‖ * (1 + (m τ : ℝ)) ^ N * (1 + ‖v‖) ^ N ≤ α f) ∧
    (∀ τ f, Integrable (F τ f)) ∧
    (∀ N : ℕ, ∃ β : Seminorm ℂ T, Continuous β ∧ ∀ τ f,
      (∫ v, ‖F τ f v‖) * (1 + (m τ : ℝ)) ^ N ≤ β f ∧
      ∀ X, ‖heightCoefficient (F τ f) X‖ * (1 + (m τ : ℝ)) ^ N ≤ β f) ∧
    ∀ τ X, Continuous (fun f => heightCoefficient (F τ f) X)

end Langlands.Stabilization.Local.WeightedReal
