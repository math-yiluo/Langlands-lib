import Langlands.Stabilization.Local.WeightedReal.HeightFourier
import Langlands.Analysis.ManifoldTestDistribution
import Mathlib.Analysis.Normed.Module.Seminorm.Basic

/-! # Rapid decay after a projected height cutoff -/

noncomputable section

open MeasureTheory Langlands.Analysis
open scoped Manifold

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- The absolute moment of the height transform for the frequency map `i`. -/
def cutoffMoment {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    [MeasurableSpace B] [BorelSpace B] (i : B →L[ℝ] A) (b : B → ℂ) (N : ℕ) : ℝ :=
  ∫ t, (1 + ‖i t‖) ^ N * ‖heightHat b (-t)‖

/-- Uniform estimate for a finite sum of spectral families on the imaginary axis.
The input seminorms are taken on the original test space, so they may already
include pullback along the different constant term maps. -/
def HeightDecayStatement
    (A : Type*) [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    (B : Type*) [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B]
    (T : Type*) [AddCommGroup T] [Module ℂ T] [TopologicalSpace T]
    (P : Type*) [SeminormedAddCommGroup P] (ι κ : Type*) : Prop :=
  ∀ (i : B →L[ℝ] A) (b : ManifoldTestFunction 𝓘(ℝ, B) B) (N : ℕ),
    Integrable (fun t => (1 + ‖i t‖) ^ N * ‖heightHat b.val (-t)‖) ∧
    ∀ (s : Finset κ) (d : κ → ℂ) (μ : ι → P) (J : κ → ι → T → A → ℂ)
      (α : κ → Seminorm ℂ T),
    (∀ k ∈ s, Continuous (α k)) →
    (∀ k ∈ s, ∀ τ f, Continuous (J k τ f)) →
    (∀ k ∈ s, ∀ τ f v, ‖J k τ f v‖ * (1 + ‖μ τ‖) ^ N * (1 + ‖v‖) ^ N ≤ α k f) →
    let F := fun τ f v => ∑ k ∈ s, d k * J k τ f v
    ∃ β : Seminorm ℂ T, Continuous β ∧
      (∀ f, β f = cutoffMoment i b.val N * ∑ k ∈ s, ‖d k‖ * α k f) ∧
      ∀ τ f u,
        Integrable (fun t => F τ f (u + i t) * heightHat b.val (-t)) ∧
        spectralCutoff i (F τ f) b.val u =
          ∑ k ∈ s, d k * spectralCutoff i (J k τ f) b.val u ∧
        ‖spectralCutoff i (F τ f) b.val u‖ * (1 + ‖μ τ‖) ^ N * (1 + ‖u‖) ^ N ≤ β f ∧
        ‖spectralCutoff i (F τ f) b.val u‖ * (1 + ‖μ τ‖ + ‖u‖) ^ N ≤ β f

end Langlands.Stabilization.Local.WeightedReal
