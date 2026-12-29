import Langlands.TraceFormula.Ordinary.WeightedCharacter.BanachWeight
import Langlands.LinearAlgebra.GMFamilyOrthogonalSetLimitStatement

/-! # Estimating a weighted limit on a complex circle -/

noncomputable section

open Filter Metric Langlands.GMFamily Langlands.TraceFormula.Ordinary.WeightedCharacter
  Langlands.TraceFormula.Ordinary.WeightedCharacter.BanachWeight
open scoped Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v

/-- The complex ray sum extends at the origin with the given real weighted limit.
A bound for the chamber numerators on the circle costs one inverse power of its
radius for each relative direction. -/
def ChamberCircleStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    ∀ (ξ : StrongDual ℝ a), ξ ∈ regular R a →
    ∀ {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V]
      (B : Finset E → StrongDual ℝ a → V) (W : V),
    Tendsto (weightedSum R a B) (𝓝[regular R a] 0) (𝓝 W) →
    ∀ (r : ℝ), 0 < r → ∀ (F : Finset E → ℂ → V) (M : Finset E → ℝ),
      (∀ S ∈ parabolics R a, AnalyticOnNhd ℂ (F S) (closedBall 0 r)) →
      (∀ S ∈ parabolics R a, ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), F S (t : ℂ) = B S (t • ξ)) →
      (∀ S ∈ parabolics R a, ∀ z ∈ sphere (0 : ℂ) r, ‖F S z‖ ≤ M S) →
      let d := Module.finrank ℝ (relativeSpace R a)
      ∃ g : ℂ → V, AnalyticOnNhd ℂ g (closedBall 0 r) ∧ g 0 = W ∧
        (∀ z ≠ 0, g z = (z ^ d)⁻¹ • ∑ S ∈ parabolics R a, (theta a S ξ)⁻¹ • F S z) ∧
        ‖W‖ ≤ (∑ S ∈ parabolics R a, ‖(theta a S ξ)⁻¹‖ * M S) / r ^ d

end Langlands.Stabilization.Local.WeightedReal
