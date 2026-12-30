import Langlands.Stabilization.Local.WeightedReal.HeightEstimates

/-! # Elliptic estimates from rapid bounds on spectral values -/

noncomputable section

open Langlands.Analysis Langlands.Endoscopy.Archimedean.PW Set
open scoped Manifold RealInnerProductSpace NNReal

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- The fixed-Levi estimates from complementary support and continuous spectral
values with rapid seminorm bounds. -/
def RapidEstimatesStatement (n : ℕ)
    (B : Type*) [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B]
    (T : Type*) [AddCommGroup T] [Module ℂ T] [TopologicalSpace T]
    (ι κ : Type*) (C : κ → Type*) [∀ k, NormedAddCommGroup (C k)] [∀ k, NormedSpace ℝ (C k)] :
    Prop :=
  let V := EuclideanSpace ℝ (Fin n)
  ∀ (p : V →L[ℝ] B) (i : B →L[ℝ] V), (∀ X t, ⟪i t, X⟫ = ⟪t, p X⟫) →
    ∀ (b : ManifoldTestFunction 𝓘(ℝ, B) B) (m : ι → ℝ≥0)
      (s : Finset κ) (d : κ → ℂ) (q : ∀ k, V →L[ℝ] C k) (S : ∀ k, Set (C k))
      (J : κ → ι → V → T →ₗ[ℂ] ℂ),
    (∀ k ∈ s, ∀ τ f, Continuous (fun v => J k τ v f)) →
    (∀ k ∈ s, Function.Injective (p.prod (q k))) →
    (∀ k ∈ s, IsCompact (S k)) →
    (∀ k ∈ s, ∀ τ f, MapsTo (q k) (tsupport (heightCoefficient (fun v => J k τ v f))) (S k)) →
    (∀ N : ℕ, ∃ α : κ → Seminorm ℂ T, (∀ k ∈ s, Continuous (α k)) ∧
      ∀ k ∈ s, ∀ τ f v, ‖J k τ v f‖ * (1 + (m τ : ℝ)) ^ N * (1 + ‖v‖) ^ N ≤ α k f) →
    ∃ (r : Radius) (F : T →ₗ[ℂ] (fixedHeightData n m).Family),
      EllipticEstimates (fixedHeightData n m) r F ∧
      (∀ f τ (w : Parameter n), F f τ w = ∑ k ∈ s, d k * heightLaplace
        (fun x => heightCoefficient (fun v => J k τ v f) x * b.val (p x)) (WithLp.ofLp w)) ∧
      ∀ f τ (u : V), F f τ (WithLp.toLp 2 (shiftedHeightParameter 0 u)) =
        spectralCutoff i (fun v => ∑ k ∈ s, d k * J k τ v f) b.val u

end Langlands.Stabilization.Local.WeightedReal
