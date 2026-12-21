import Langlands.Stabilization.Local.WeightedReal.CutoffExtension
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Order zero estimates and height cutoffs for orbital densities -/

noncomputable section

open Langlands.Analysis MeasureTheory Filter
open scoped Manifold ContDiff Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- Analytic implication of the measure description in Arthur, Corollary 6.2,
used for the continuity assertion of MW V.1.3. The parameter map can cover
several orbits and need not be proper. The absolute mass over each compact
set controls the form, and one height cutoff suffices for the extension. -/
def OrbitalDensityStatement
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type*) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [MeasurableSpace X] [BorelSpace X]
    (Q : Type*) [MeasurableSpace Q] (μ : Measure Q) (p : Q → X) (w : Q → ℂ) : Prop :=
  letI := testTopology E X
  Measurable p → (∀ K : Set X, IsCompact K → IntegrableOn w (p ⁻¹' K) μ) →
  ∃ J : ManifoldTestFunction 𝓘(ℝ, E) X →ₗ[ℂ] ℂ, Continuous J ∧
    (∀ f, Integrable (fun q => w q * f.val (p q)) μ ∧ J f = ∫ q, w q * f.val (p q) ∂μ) ∧
    (∀ (K : Set X), IsCompact K → ∀ (f : ManifoldTestFunction 𝓘(ℝ, E) X),
      tsupport f.val ⊆ K → ∀ B : ℝ, (∀ x ∈ K, ‖f.val x‖ ≤ B) →
        ‖J f‖ ≤ (∫ q in p ⁻¹' K, ‖w q‖ ∂μ) * B) ∧
    ∀ (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (A : Type*) [TopologicalSpace A] [T2Space A] [SecondCountableTopology A]
      [ChartedSpace V A] [IsManifold 𝓘(ℝ, V) ∞ A]
      (H : X → A) (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ H) (a : A),
      (∀ᵐ q ∂μ, H (p q) = a) →
      letI := almostCompactTopology E V H
      (∃ b : ManifoldTestFunction 𝓘(ℝ, V) A, ∀ᶠ y in 𝓝 a, b.val y = 1) ∧
      ∃ L : almostCompact E V H →ₗ[ℂ] ℂ, Continuous L ∧
        L.comp (includeCompactTest E V hH) = J ∧
        (∀ f, Integrable (fun q => w q * f.val (p q)) μ ∧ L f = ∫ q, w q * f.val (p q) ∂μ) ∧
        ∀ (b : ManifoldTestFunction 𝓘(ℝ, V) A) (f : almostCompact E V H),
          J (cutoffFamily E V H f b) = b.val a * L f

end Langlands.Stabilization.Local.WeightedReal
