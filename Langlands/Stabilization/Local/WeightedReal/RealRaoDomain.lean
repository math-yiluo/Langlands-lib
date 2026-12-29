import Langlands.Endoscopy.Weighted.RaoDomain

/-! # The real open domain in Rao coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Endoscopy.Weighted Unramified
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie
open scoped Langlands.Endoscopy.Weighted.RationalLie

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- The real parabolic orbit is open in the degree at least two part.
It is stable under positive real dilations and addition of higher weights. -/
def RealRaoDomainStatement
    {G : GroupScheme (Spec (CommRingCat.of ℝ))} [IsAffine G.X.left]
    [IsAffineHom G.X.hom] [Smooth G.X.hom]
    (χ : (Gm (Spec (CommRingCat.of ℝ))).toGrp ⟶ G)
    (X : RationalLie.Space G) (β : LinearMap.BilinForm ℝ (RationalLie.Space G))
    {α : Type} [Fintype α] (i : (α → ℝ) →ₗ[ℝ] RationalLie.Space G) : Prop :=
  let O := raoDomain χ X i
  β.IsSymm → β.Nondegenerate → β.lieInvariant (RationalLie.Space G) →
  ((∃ Y, IsSl2Triple (Lie.cocharacterLieVector χ) X Y) ∨
    (X = 0 ∧ Lie.cocharacterLieVector χ = 0)) →
  LinearMap.range i = RationalLie.weightsFrom χ 2 →
  IsOpen O ∧ (∃ x₀ ∈ O, i x₀ = X) ∧
    ∀ (x : α → ℝ), x ∈ O → ∀ c : ℝ, 0 < c →
      ∀ y, i y ∈ RationalLie.weightsFrom χ 3 → c • x + y ∈ O

#check RealRaoDomainStatement

end Langlands.Stabilization.Local.WeightedReal
