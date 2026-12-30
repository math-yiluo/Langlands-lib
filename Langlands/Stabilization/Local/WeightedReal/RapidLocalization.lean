import Langlands.Stabilization.Local.WeightedReal.HeightLocalization

/-! # Localization for spectral distributions with rapidly decreasing values -/

noncomputable section

open Langlands.Analysis Set MeasureTheory
open scoped ContDiff Manifold FourierTransform RealInnerProductSpace

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- Spectral translation for a family of linear forms, with a phase for affine heights. -/
def SpectralModulation (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (H : M → B) (p : A → B) (J : A → ManifoldTestFunction 𝓘(ℝ, E) M →ₗ[ℂ] ℂ) : Prop :=
  ∀ ξ : B →L[ℝ] ℝ, ∃ (u : A) (c : ℂ),
    (∀ X, c * (𝐞 ⟪u, X⟫ : ℂ) = planeWave ξ (p X)) ∧
    ∀ f g : ManifoldTestFunction 𝓘(ℝ, E) M, (∀ y, g.val y = planeWave ξ (H y) * f.val y) →
      ∀ v, J v g = c * J (v + u) f

/-- The continuous extension in the test variable and smooth dependence on height
follow from separate continuity, rapid bounds on values and spectral translation. -/
def RapidLocalizationStatement
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (A : Type*) [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]
    (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    (H : M → B) (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ H) : Prop :=
  letI := testTopology E M
  letI := almostCompactTopology E B H
  let Test := ManifoldTestFunction 𝓘(ℝ, E) M
  ∀ p : A → B, ContDiff ℝ ∞ p → ∀ J : A → Test →ₗ[ℂ] ℂ,
    (∀ v, Continuous (J v)) → (∀ f, Continuous (fun v => J v f)) →
    (∀ f (N : ℕ), ∃ D : ℝ, ∀ v, ‖J v f‖ * (1 + ‖v‖) ^ N ≤ D) →
    SpectralModulation E H p J →
    let F := fun f => heightCoefficient (fun v => J v f)
    (∀ f, Integrable (fun v => J v f) ∧ ContDiff ℝ ∞ (F f)) ∧
    (∀ X, Continuous (fun f => F f X)) ∧
    (∀ f g : Test, ∀ b : B → ℂ, ContDiff ℝ ∞ b → (∀ y, g.val y = b (H y) * f.val y) →
      ∀ X, F g X = b (p X) * F f X) ∧
    (∀ f, MapsTo p (tsupport (F f)) (H '' tsupport f.val)) ∧
    ∃ L : A → almostCompact E B H →ₗ[ℂ] ℂ, (∀ X, Continuous (L X)) ∧
      (∀ g, ContDiff ℝ ∞ (fun X => L X g)) ∧
      (∀ X f, L X (includeCompactTest E B hH f) = F f X) ∧
      (∀ X g b, F (cutoffFamily E B H g b) X = b.val (p X) * L X g) ∧
      ∀ X (L' : almostCompact E B H →ₗ[ℂ] ℂ), Continuous L' →
        (∀ f, L' (includeCompactTest E B hH f) = F f X) → L' = L X

end Langlands.Stabilization.Local.WeightedReal
