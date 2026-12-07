import Langlands.Representation.Archimedean.WeakTaylorNormalization

/-!
# One-variable pole cancellation for weakly analytic operator families

An injective value of one factor forces the other factor to vanish to the order
of a scalar in their composite.
-/

noncomputable section

open Filter Langlands.Archimedean.RealBlockMultiplierAnalytic
open scoped Topology

namespace Langlands.Archimedean.WeakTaylorAffineIntertwiner

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Weakly analytic linear maps with locally finite-dimensional ranges on each input
admit factorial-normalized Taylor coefficients. If the reverse map is injective at
zero and the composite is divisible by `z ^ q`, division of the forward map by
`z ^ q` has a weakly analytic extension given by its coefficient of degree `q`. -/
def WeakTaylorPoleCancellationStatement : Prop :=
  ∀ (T : ℂ → V →ₗ[ℂ] W) (U : ℂ → W →ₗ[ℂ] V) (b : ℂ → ℂ) (q : ℕ),
    (∀ v, IsWeaklyAnalyticAt (fun z => T z v) 0) →
    (∀ w, IsWeaklyAnalyticAt (fun z => U z w) 0) →
    (∀ v, ∃ L : Submodule ℂ W, FiniteDimensional ℂ L ∧ ∀ᶠ z in 𝓝 (0 : ℂ), T z v ∈ L) →
    (∀ w, ∃ L : Submodule ℂ V, FiniteDimensional ℂ L ∧ ∀ᶠ z in 𝓝 (0 : ℂ), U z w ∈ L) →
    AnalyticAt ℂ b 0 → (q : ℕ∞) ≤ analyticOrderAt b 0 →
    Function.Injective (U 0) →
    (∀ᶠ z in 𝓝 (0 : ℂ), (U z).comp (T z) = b z • LinearMap.id) →
    ∃ A : ℕ → V →ₗ[ℂ] W, HasWeakTaylorCoefficients T A ∧
      (∀ d < q, A d = 0) ∧
      (∀ v, IsWeaklyAnalyticAt (fun z => divideParameterPower T (A q) q z v) 0) ∧
      HasWeakTaylorCoefficients (divideParameterPower T (A q) q) (fun d => A (q + d))

end Langlands.Archimedean.WeakTaylorAffineIntertwiner
