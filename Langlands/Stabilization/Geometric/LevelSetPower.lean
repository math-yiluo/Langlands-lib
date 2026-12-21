import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.Distribution.Support
import Mathlib.Analysis.Complex.Basic

/-! # Multipliers vanishing on the support of a distribution -/

set_option autoImplicit false

open TopologicalSpace
open scoped ContDiff Distributions

universe u

namespace Langlands.Stabilization.Geometric

/-- On a fixed compact set one exponent works for all smooth scalar multipliers
vanishing on the support of a given distribution, including at singular levels. -/
def LevelSetPowerStatement
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Ω : Opens E) (T : 𝓓(Ω, ℂ) →L[ℂ] ℂ) (K : Compacts E)
    (_hK : (K : Set E) ⊆ Ω) : Prop :=
  ∃ m : ℕ, ∀ b : E → ℂ, ContDiffOn ℝ ∞ b Ω →
    Distribution.IsVanishingOn (⇑T) {x : E | b x ≠ 0} →
    ∀ n : ℕ, m ≤ n → ∀ f : 𝓓(Ω, ℂ), tsupport f ⊆ K →
      ∃ g : 𝓓(Ω, ℂ), (∀ x : E, g x = (b x) ^ n * f x) ∧ T g = 0

end Langlands.Stabilization.Geometric
