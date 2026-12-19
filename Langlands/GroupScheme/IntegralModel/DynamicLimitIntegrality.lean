import Langlands.GroupScheme.IntegralModel.ClosedSubgroupIntegralPoints
import Langlands.GroupScheme.IntegralModel.DynamicCellFactors
import Langlands.GroupScheme.IntegralModel.SplitIntegralPoints
import Langlands.GroupScheme.Dynamic.BaseChange
import Langlands.GroupScheme.Dynamic.Decomposition
import Langlands.GroupScheme.Dynamic.Functoriality
import Langlands.GroupScheme.Dynamic.Uniqueness

/-! # Integrality of the Levi component of an integral point of a dynamic parabolic -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.IntegralModel

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K]
    {G : GroupScheme (Spec (CommRingCat.of K))}

/-- If `w` lies in the generic dynamic unipotent subgroup and `y` in the generic dynamic
centralizer of the generic fibre of an integral cocharacter `χ` of an integral model `M`, and
`w * y` is integral, then `y` is integral. -/
theorem mem_integralPoints_of_unipotent_mul (M : IntegralModel R K G) [IsSeparated G.X.hom]
    (χ : (Gm (Spec (CommRingCat.of R))).toGrp ⟶ M.group) {w y : rationalPoints G}
    (hw : w ∈ (Dynamic.unipotent (Dynamic.baseChangeCocharacter (Spec.algebraMap R K) χ ≫
      M.genericIso.hom)).carrier (Over.mk (𝟙 _)))
    (hy : y ∈ (Dynamic.centralizer (Dynamic.baseChangeCocharacter (Spec.algebraMap R K) χ ≫
      M.genericIso.hom)).carrier (Over.mk (𝟙 _)))
    (hwy : w * y ∈ M.integralPoints) : y ∈ M.integralPoints := by
  have : IsAffine M.group.X.left := isAffine_of_isAffineHom M.group.X.hom
  set χK := Dynamic.baseChangeCocharacter (Spec.algebraMap R K) χ ≫ M.genericIso.hom with hχK
  have hlim : Dynamic.HasLimit χK (w * y) y := by
    have h := Dynamic.HasLimit.mul χK ((Dynamic.mem_unipotent χK).1 hw)
      (Dynamic.hasLimit_of_mem_centralizer χK hy)
    rwa [one_mul] at h
  have hP : w * y ∈ (Dynamic.parabolic χK).carrier _ := hlim.mem_parabolic
  rw [← (isRepresentedBy_generic_parabolic M χ _
    (Dynamic.Affine.isRepresentedBy_parabolicHom χ)).2, SubgroupFunctor.mem_range] at hP
  have hmem : w * y ∈ M.integralPoints ⊓
      (rationalPoints.map (M.genericHom (Dynamic.Affine.parabolicHom χ))).range :=
    ⟨hwy, hP⟩
  rw [M.integralPoints_inf_range_genericHom _ (Dynamic.Affine.isClosedSubgroup_parabolicHom χ)]
    at hmem
  obtain ⟨p, hp⟩ := hmem
  have hx : rationalPoints.map (Dynamic.Affine.parabolicHom χ) p ∈
      (Dynamic.parabolic χ).carrier _ := by
    rw [← (Dynamic.Affine.isRepresentedBy_parabolicHom χ).2]
    exact SubgroupFunctor.mem_range.2 ⟨p, rfl⟩
  obtain ⟨e, he⟩ := hx
  have hK := (Dynamic.hasLimit_baseChange_iff (Spec.algebraMap R K) χ
    (baseChangeSectionHom (Spec.algebraMap R K) M.group
      (rationalPoints.map (Dynamic.Affine.parabolicHom χ) p))
    (baseChangeSectionHom (Spec.algebraMap R K) M.group (Dynamic.evalZero e))).mpr (by
      rw [baseChangePointsEquiv_baseChangeSectionHom,
        baseChangePointsEquiv_baseChangeSectionHom]
      exact ⟨_, he.whiskerRight χ _, Dynamic.evalZero_whiskerRight _ e⟩)
  have hG := hK.comp_hom _ M.genericIso.hom
  have hwy' : baseChangeSectionHom (Spec.algebraMap R K) M.group
      (rationalPoints.map (Dynamic.Affine.parabolicHom χ) p) ≫ M.genericIso.hom.hom.hom =
        w * y := hp
  rw [hwy'] at hG
  exact ⟨Dynamic.evalZero e, (Dynamic.HasLimit.unique χK hlim hG).symm⟩

end Langlands.GroupScheme.IntegralModel
