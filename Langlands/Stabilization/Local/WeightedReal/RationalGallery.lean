import Langlands.Stabilization.Local.WeightedReal.RationalWeight

/-! # Rational bounds along galleries -/

noncomputable section

open Langlands.GMFamily

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w

/-- A common bound on the sums of reciprocal pole distances for adjacent
transitions propagates to all chambers, at cost at most one such bound per
chamber other than the base. Targets may vary with the chamber. -/
def RationalGalleryStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R →
    ∀ {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      {K : Finset E → Type w} [∀ S, NormedAddCommGroup (K S)] [∀ S, InnerProductSpace ℂ (K S)]
      (N : ∀ S, StrongDual ℝ a → H ≃ₗᵢ[ℂ] K S) (x ξ : StrongDual ℝ a)
      (L₀ L : ℝ), 0 ≤ L →
      (∃ P ∈ parabolics R a, HasRationalRay (N P) x ξ L₀) →
      (∀ S ∈ parabolics R a, ∀ T ∈ parabolics R a, ∀ v : a, IsAdjacentAlong R a S T v →
        HasRationalRay (fun y => (N T y).symm.trans (N S y)) x ξ L) →
      ∀ S ∈ parabolics R a, HasRationalRay (N S) x ξ
        (L₀ + (((parabolics R a).card - 1 : ℕ) : ℝ) * L)

end Langlands.Stabilization.Local.WeightedReal
