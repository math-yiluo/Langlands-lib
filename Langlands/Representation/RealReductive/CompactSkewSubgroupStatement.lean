import Langlands.Geometry.Manifold.LinearLieGroup.ClosedSubgroup

open Langlands.LinearLieGroup

set_option autoImplicit false

namespace Langlands.RealReductive

universe u

/-- The subgroup preserving a positive quadratic form by left multiplication
is compact and its Lie algebra is cut out by infinitesimal invariance. -/
def CompactSkewSubgroupStatement
    {A : Type u} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [FiniteDimensional ℝ A] (G : Subgroup Aˣ) : Prop :=
  ∀ (hG : IsClosed (G : Set Aˣ)) (B : A →ₗ[ℝ] A →ₗ[ℝ] ℝ),
    (∀ y : A, y ≠ 0 → 0 < B y y) →
    ∃ (K : Subgroup Aˣ) (hK : IsCompact (K : Set Aˣ)), K ≤ G ∧
      (∀ g : Aˣ, g ∈ K ↔ g ∈ G ∧ ∀ y : A, B (g.val * y) (g.val * y) = B y y) ∧
      ∀ X : A, X ∈ lieSubmodule K hK.isClosed ↔ X ∈ lieSubmodule G hG ∧
        ∀ y : A, B (X * y) y + B y (X * y) = 0

end Langlands.RealReductive
