import Langlands.LinearAlgebra.GMFamilyRootGeometry

/-! # Restricting roots to an apartment of fixed points -/

noncomputable section
open Classical
open scoped RealInnerProductSpace

namespace Langlands.Stabilization.Local.WeightedPadic
open GMFamily

universe u v

/-- Project a possibly nonreduced root system to the fixed space of a symmetry.
The assumption that no root vanishes there is essential. -/
def FixedApartmentRootsStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {B : Type v} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {R : Finset E}, IsRootSet R →
    ∀ (σ : E ≃ₗᵢ[ℝ] E), (∀ x ∈ R, σ x ∈ R) →
    ∀ (i : B →ₗᵢ[ℝ] E), (∀ x, σ x = x ↔ ∃ y, i y = x) →
    ∀ (p : E →ₗ[ℝ] B), (∀ x y, ⟪p x, y⟫ = ⟪x, i y⟫) →
      (∀ x ∈ R, p x ≠ 0) → IsRootSet (R.image p)

#check FixedApartmentRootsStatement

end Langlands.Stabilization.Local.WeightedPadic
