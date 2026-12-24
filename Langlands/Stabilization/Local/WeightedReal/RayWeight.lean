import Langlands.TraceFormula.Ordinary.WeightedCharacter.BanachWeight
import Mathlib.Analysis.Meromorphic.Order

/-! # Removing poles of a weighted chamber sum by compact type limits -/

noncomputable section

open Filter Langlands.GMFamily Langlands.TraceFormula.Ordinary.WeightedCharacter.BanachWeight
open scoped Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w z

/-- The chamber sum on a line, with the values already applied to a vector. -/
def rayAction {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : Finset E) (a : Submodule ℝ E) (ξ : StrongDual ℝ a)
    {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V] (c : Finset E → ℝ → V) (t : ℝ) : V :=
  ∑ S ∈ parabolics R a, (theta a S (t • ξ))⁻¹ • c S t

/-- The component graph of the block weights contains every vector with
meromorphic chamber actions on a regular line compatible with the blocks.
The value of the operator is the value of the analytic extension there. -/
def RayWeightStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E) (ξ : StrongDual ℝ a), ξ ∈ regular R a →
    ∀ {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V]
      (D : Submodule ℂ V) (W : D →ₗ[ℂ] V)
      {I : Type w} {H : I → Type z} [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℂ (H i)]
      (ℓ : ∀ i, V →L[ℂ] H i) (M : ∀ i, H i →L[ℂ] H i)
      (B : ∀ i, Finset E → StrongDual ℝ a → H i →L[ℂ] H i),
      (∀ x y : V, (∃ hx : x ∈ D, W ⟨x, hx⟩ = y) ↔ ∀ i, ℓ i y = M i (ℓ i x)) →
      (∀ i, Tendsto (weightedSum R a (B i)) (𝓝[regular R a] 0) (𝓝 (M i))) →
      ∀ (x : V) (c : Finset E → ℝ → V),
        (∀ S ∈ parabolics R a, MeromorphicAt (c S) 0) →
        (∀ i, ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ S ∈ parabolics R a, ℓ i (c S t) = B i S (t • ξ) (ℓ i x)) →
        ∃ (hx : x ∈ D) (g : ℝ → V), AnalyticAt ℝ g 0 ∧ rayAction R a ξ c =ᶠ[𝓝[≠] 0] g ∧
          g 0 = W ⟨x, hx⟩ ∧ Tendsto (rayAction R a ξ c) (𝓝[≠] 0) (𝓝 (W ⟨x, hx⟩))

end Langlands.Stabilization.Local.WeightedReal
