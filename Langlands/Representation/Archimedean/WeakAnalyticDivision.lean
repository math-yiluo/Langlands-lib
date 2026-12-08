import Langlands.Representation.Archimedean.RealBlockMultiplierAnalytic

/-!
# Simultaneous analytic division on a complex line

A scalar denominator and an operator numerator with an injective reverse
value admit division by the same parameter power.
-/

open Filter Langlands.Archimedean.RealBlockMultiplierAnalytic
open scoped Topology

namespace Langlands.Archimedean.WeakTaylorAffineIntertwiner

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- In a scalar composite `U z ∘ T z = (d z * e z) • id` near zero, an
injective `U 0` allows both `T` and `d` to be divided by the zero of `d` at
the origin. The divided denominator is nonzero at zero. -/
def WeakAnalyticDivisionStatement : Prop :=
  ∀ (T : ℂ → V →ₗ[ℂ] W) (U : ℂ → W →ₗ[ℂ] V) (d e : ℂ → ℂ),
    (∀ z v, IsWeaklyAnalyticAt (fun t => T t v) z) →
    (∀ w, IsWeaklyAnalyticAt (fun t => U t w) 0) →
    (∀ v, ∃ L : Submodule ℂ W, FiniteDimensional ℂ L ∧ ∀ᶠ z in 𝓝 (0 : ℂ), T z v ∈ L) →
    (∀ w, ∃ L : Submodule ℂ V, FiniteDimensional ℂ L ∧ ∀ᶠ z in 𝓝 (0 : ℂ), U z w ∈ L) →
    (∀ z, AnalyticAt ℂ d z) → (∃ z, d z ≠ 0) → AnalyticAt ℂ e 0 →
    Function.Injective (U 0) →
    (∀ᶠ z in 𝓝 (0 : ℂ), (U z).comp (T z) = (d z * e z) • LinearMap.id) →
    ∃ (q : ℕ) (d' : ℂ → ℂ) (T' : ℂ → V →ₗ[ℂ] W),
      (∀ z, AnalyticAt ℂ d' z) ∧ d' 0 ≠ 0 ∧
      (∀ z v, IsWeaklyAnalyticAt (fun t => T' t v) z) ∧
      (∀ z, d z = z ^ q * d' z) ∧ (∀ z, T z = z ^ q • T' z)

end Langlands.Archimedean.WeakTaylorAffineIntertwiner
