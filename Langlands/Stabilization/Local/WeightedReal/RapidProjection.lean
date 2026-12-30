import Langlands.Stabilization.Local.WeightedReal.HeightType
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! # Fourier inversion after a projected cutoff with rapid spectral values -/

noncomputable section

open Langlands.Analysis MeasureTheory Set
open scoped Manifold RealInnerProductSpace SchwartzMap ContDiff

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- Rapid decay of values suffices for smooth height coefficients. With a
complementary support projection, the spectral cutoff is a Schwartz function. -/
def RapidProjectionStatement (n : ℕ)
    (B : Type*) [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B]
    (C : Type*) [NormedAddCommGroup C] [NormedSpace ℝ C] : Prop :=
  let V := EuclideanSpace ℝ (Fin n)
  ∀ J : V → ℂ, Continuous J → (∀ N : ℕ, ∃ D : ℝ, ∀ v, ‖J v‖ * (1 + ‖v‖) ^ N ≤ D) →
    Integrable J ∧ ContDiff ℝ ∞ (heightCoefficient J) ∧
    ∀ (p : V →L[ℝ] B) (i : B →L[ℝ] V), (∀ X t, ⟪i t, X⟫ = ⟪t, p X⟫) →
      ∀ (q : V →L[ℝ] C) (S : Set C), Function.Injective (p.prod q) → IsCompact S →
      MapsTo q (tsupport (heightCoefficient J)) S →
      ∀ b : ManifoldTestFunction 𝓘(ℝ, B) B,
        let h := fun X => heightCoefficient J X * b.val (p X)
        HasCompactSupport h ∧ heightCoefficient (spectralCutoff i J b.val) = h ∧
        spectralCutoff i J b.val = heightHat h ∧
        ∃ F : 𝓢(V, ℂ), ⇑F = spectralCutoff i J b.val

end Langlands.Stabilization.Local.WeightedReal
