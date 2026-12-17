import Langlands.GroupScheme.Lie.SubgroupCellDimension
import Langlands.GroupScheme.TranslationLaws
import Langlands.AlgebraicGeometry.FieldSmoothTopologicalKrullDimProof
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! # Dimension of a smooth affine group by translation -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.Lie

set_option backward.isDefEq.respectTransparency false

/-- Over an algebraically closed field, translations carry the stalk dimension
at the identity to every closed point, including on the other components. -/
theorem topologicalKrullDim_eq_finrank_kernel {K : Type u} [Field K] [IsAlgClosed K]
    (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffineHom G.X.hom] [Smooth G.X.hom] :
    topologicalKrullDim G.X.left = (Module.finrank K (Additive (lieKernel G K)) : WithBot ℕ∞) := by
  refine le_antisymm ?_ (finrank_kernel_cast_le_topologicalKrullDim G)
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  apply Langlands.AlgebraicGeometry.FieldSmoothTopologicalKrullDim.topologicalKrullDim_le_of_stalk
  intro x hx
  let e : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ G.X := 1
  let s : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ G.X :=
    Over.homMk (pointOfClosedPoint G.X.hom x hx) (pointOfClosedPoint_comp _ _ _)
  let T := CommonAffine.translationIso G s
  have h : e ≫ T.hom = s := (CommonAffine.section_comp_translation G s e).trans (mul_one _)
  have he : T.hom.left (e.left (IsLocalRing.closedPoint K)) = x := by
    change (e ≫ T.hom).left _ = x
    rw [h]
    exact pointOfClosedPoint_apply _ _ _ _
  have : IsIso T.hom.left := (Over.forget _).map_isIso T.hom
  have hd := Langlands.AlgebraicGeometry.stalk_ringKrullDim_eq_of_flat_locallyQuasiFinite
    T.hom.left (e.left (IsLocalRing.closedPoint K))
  rw [he] at hd
  exact ((finrank_kernel_cast_eq_ringKrullDim G).trans hd).symm.le

end Langlands.GroupScheme.Lie
