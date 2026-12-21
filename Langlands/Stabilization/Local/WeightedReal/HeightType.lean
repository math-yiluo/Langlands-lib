import Langlands.Stabilization.Local.WeightedReal.HeightFourier
import Langlands.Analysis.CompactHeightLaplace
import Langlands.Analysis.ManifoldTestDistribution

/-! # Entire extension and exponential type from a projected height support -/

noncomputable section

open Langlands.Analysis Set
open scoped ContDiff Manifold

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- The positive height exponential, expressed using the negative phase in
`compactHeightLaplace`. -/
def heightLaplace {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ) (z : Fin n → ℂ) : ℂ :=
  compactHeightLaplace f (-z)

/-- Entire transform extending the positive Fourier pairing, with rapid decay
modulo the exponential of `r` times the norm of the real part. -/
def HasHeightType {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ) (r : ℝ) : Prop :=
  Differentiable ℂ (heightLaplace f) ∧
  (∀ u, heightLaplace f (shiftedHeightParameter 0 u) = heightHat f u) ∧
  ∀ N : ℕ, ∃ D : ℝ, 0 < D ∧ ∀ z : Fin n → ℂ,
    ‖heightLaplace f z‖ * (1 + ‖z‖) ^ N ≤ D * Real.exp (r * ‖fun j => (z j).re‖)

/-- The support and exponential type are uniform for a fixed cutoff and fixed
projected support, whenever the two projections together separate heights. -/
def HeightTypeStatement (n : ℕ)
    (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    (C : Type*) [NormedAddCommGroup C] [NormedSpace ℝ C] : Prop :=
  let V := EuclideanSpace ℝ (Fin n)
  (∀ K : Set V, IsCompact K → ∃ r : ℝ, 0 < r ∧ ∀ f : V → ℂ,
    ContDiff ℝ ∞ f → tsupport f ⊆ K → HasHeightType f r) ∧
  ∀ (p : V →L[ℝ] B) (q : V →L[ℝ] C), Function.Injective (p.prod q) →
    ∀ (b : ManifoldTestFunction 𝓘(ℝ, B) B) (S : Set C), IsCompact S →
      ∃ (K : Set V) (r : ℝ), IsCompact K ∧ 0 < r ∧
        ∀ F : V → ℂ, ContDiff ℝ ∞ F → MapsTo q (tsupport F) S →
          let f := fun x => F x * b.val (p x)
          ContDiff ℝ ∞ f ∧ tsupport f ⊆ K ∧ HasHeightType f r

end Langlands.Stabilization.Local.WeightedReal
