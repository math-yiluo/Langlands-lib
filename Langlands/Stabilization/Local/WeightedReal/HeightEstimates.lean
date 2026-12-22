import Langlands.Stabilization.Local.WeightedReal.PaleyWienerLift
import Langlands.Stabilization.Local.WeightedReal.HeightDecay
import Langlands.Stabilization.Local.WeightedReal.HeightType
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! # Fixed-Levi estimates in elliptic Paley–Wiener coordinates -/

noncomputable section

open Langlands.Analysis Langlands.Endoscopy.Archimedean.PW Set
open scoped Manifold RealInnerProductSpace SchwartzMap NNReal

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- The parameter dimension is fixed while the elliptic representation varies. -/
def fixedHeightData {ι : Type*} (n : ℕ) (m : ι → ℝ≥0) : Data ι where
  dim _ := n
  maxDim := n
  dim_le _ := le_rfl
  size := m

/-- Analytic passage from the individual summands in descent to the estimates
of MW V.1.2 for a fixed inducing Levi. -/
def HeightEstimatesStatement (n : ℕ)
    (B : Type*) [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B]
    (T : Type*) [AddCommGroup T] [Module ℂ T] [TopologicalSpace T]
    (ι κ : Type*) (C : κ → Type*) [∀ k, NormedAddCommGroup (C k)] [∀ k, NormedSpace ℝ (C k)] :
    Prop :=
  let V := EuclideanSpace ℝ (Fin n)
  ∀ (p : V →L[ℝ] B) (i : B →L[ℝ] V), (∀ X t, ⟪i t, X⟫ = ⟪t, p X⟫) →
    ∀ (b : ManifoldTestFunction 𝓘(ℝ, B) B) (m : ι → ℝ≥0)
      (s : Finset κ) (d : κ → ℂ) (q : ∀ k, V →L[ℝ] C k) (S : ∀ k, Set (C k))
      (J : κ → ι → T →ₗ[ℂ] 𝓢(V, ℂ)),
    (∀ k ∈ s, Function.Injective (p.prod (q k))) →
    (∀ k ∈ s, IsCompact (S k)) →
    (∀ k ∈ s, ∀ τ f, MapsTo (q k) (tsupport (heightCoefficient (J k τ f))) (S k)) →
    (∀ N : ℕ, ∃ α : κ → Seminorm ℂ T, (∀ k ∈ s, Continuous (α k)) ∧
      ∀ k ∈ s, ∀ τ f v, ‖J k τ f v‖ * (1 + (m τ : ℝ)) ^ N * (1 + ‖v‖) ^ N ≤ α k f) →
    ∃ (r : Radius) (F : T →ₗ[ℂ] (fixedHeightData n m).Family),
      EllipticEstimates (fixedHeightData n m) r F ∧
      (∀ f τ (w : Parameter n), F f τ w = ∑ k ∈ s, d k * heightLaplace
        (fun x => heightCoefficient (J k τ f) x * b.val (p x)) (WithLp.ofLp w)) ∧
      ∀ f τ (u : V), F f τ (WithLp.toLp 2 (shiftedHeightParameter 0 u)) =
        spectralCutoff i (fun v => ∑ k ∈ s, d k * J k τ f v) b.val u

end Langlands.Stabilization.Local.WeightedReal
