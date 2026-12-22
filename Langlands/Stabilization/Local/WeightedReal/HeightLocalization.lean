import Langlands.Stabilization.Local.WeightedReal.CutoffExtension
import Langlands.Stabilization.Local.WeightedReal.HeightFourier
import Langlands.Analysis.ScaledPlaneWaveAction
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! # Localization of height Fourier coefficients on smooth tests -/

noncomputable section

open Langlands.Analysis Set
open scoped ContDiff Manifold FourierTransform RealInnerProductSpace SchwartzMap

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- Spectral translation by a height character, including a constant phase for
an affine projection. The covector `ξ` measures radians. -/
def HeightModulation (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (H : M → B) (p : A → B) (J : ManifoldTestFunction 𝓘(ℝ, E) M →ₗ[ℂ] 𝓢(A, ℂ)) : Prop :=
  ∀ ξ : B →L[ℝ] ℝ, ∃ (u : A) (c : ℂ),
    (∀ X, c * (𝐞 ⟪u, X⟫ : ℂ) = planeWave ξ (p X)) ∧
    ∀ f g : ManifoldTestFunction 𝓘(ℝ, E) M, (∀ y, g.val y = planeWave ξ (H y) * f.val y) →
      ∀ v, J g v = c * J f (v + u)

/-- A continuous height coefficient with spectral translation covariance
localizes over the projected height. It extends uniquely to almost compact tests,
and every compact height cutoff computes its corresponding multiple. -/
def HeightLocalizationStatement
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (A : Type*) [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]
    (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    (H : M → B) (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ H) : Prop :=
  letI := testTopology E M
  letI := almostCompactTopology E B H
  ∀ p : A → B, Continuous p → ∀ J : ManifoldTestFunction 𝓘(ℝ, E) M →ₗ[ℂ] 𝓢(A, ℂ),
    HeightModulation E H p J → (∀ X, Continuous (fun f => heightCoefficient (J f) X)) →
    (∀ f b X, heightCoefficient (J (multiplyByCutoff E B hH b f)) X =
      b.val (p X) * heightCoefficient (J f) X) ∧
    (∀ f g : ManifoldTestFunction 𝓘(ℝ, E) M, ∀ b : B → ℂ, ContDiff ℝ ∞ b →
      (∀ y, g.val y = b (H y) * f.val y) →
      ∀ X, heightCoefficient (J g) X = b (p X) * heightCoefficient (J f) X) ∧
    (∀ f, ∃ F : 𝓢(A, ℂ), ∀ X, F X = heightCoefficient (J f) X) ∧
    (∀ f, MapsTo p (tsupport (heightCoefficient (J f))) (H '' tsupport f.val)) ∧
    ∀ X, ∃ L : almostCompact E B H →ₗ[ℂ] ℂ, Continuous L ∧
      (∀ f, L (includeCompactTest E B hH f) = heightCoefficient (J f) X) ∧
      (∀ g b, heightCoefficient (J (cutoffFamily E B H g b)) X = b.val (p X) * L g) ∧
      ∀ L' : almostCompact E B H →ₗ[ℂ] ℂ, Continuous L' →
        (∀ f, L' (includeCompactTest E B hH f) = heightCoefficient (J f) X) → L' = L

end Langlands.Stabilization.Local.WeightedReal
