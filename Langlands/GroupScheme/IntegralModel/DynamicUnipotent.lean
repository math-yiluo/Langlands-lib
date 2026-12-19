import Langlands.GroupScheme.IntegralModel.DynamicCentralizer
import Langlands.GroupScheme.Dynamic.SemidirectBaseChange
import Langlands.GroupScheme.Dynamic.SmoothOverRing

/-! # An integral model of the generic dynamic unipotent subgroup -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.GroupScheme.IntegralModel

namespace DynamicUnipotent

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]
  {G P : GroupScheme (Spec (CommRingCat.of K))}
  (M : IntegralModel R K G)

local instance : IsAffine M.group.X.left := isAffine_of_isAffineHom M.group.X.hom

variable (χ : (Gm (Spec (CommRingCat.of R))).toGrp ⟶ M.group)
  (p : P ⟶ G) (hp : IsClosedSubgroup p)
  (hχ : SubgroupFunctor.range (p ≫ M.genericIso.inv) =
    Dynamic.unipotent (Dynamic.baseChangeCocharacter (Spec.algebraMap R K) χ))

include hp hχ in
/-- The supplied subgroup and the generic dynamic unipotent subgroup represent the same
functor. -/
theorem isRepresentedBy_generic :
    (Dynamic.unipotent (Dynamic.baseChangeCocharacter (Spec.algebraMap R K) χ)).IsRepresentedBy
      (p ≫ M.genericIso.inv) := by
  have : IsClosedImmersion (p ≫ M.genericIso.inv).hom.hom.left :=
    hp.comp_iso M.genericIso.symm
  exact ⟨Over.mono_of_mono_left _, hχ⟩

/-- The generic-fibre identification of the integral dynamic unipotent subgroup, determined by
the supplied inclusion. -/
def genericIso :
    (GroupScheme.baseChange (Spec.algebraMap R K)).obj (Dynamic.Affine.unipotentScheme χ) ≅ P :=
  (Dynamic.isRepresentedBy_unipotent_baseChange (Spec.algebraMap R K)
    (Dynamic.Affine.isRepresentedBy_unipotentHom χ)).isoOfIsRepresentedBy
      (isRepresentedBy_generic M χ p hp hχ)

/-- The generic identification preserves the original subgroup homomorphism. -/
theorem genericIso_hom_comp :
    (genericIso M χ p hp hχ).hom ≫ p =
      (GroupScheme.baseChange (Spec.algebraMap R K)).map (Dynamic.Affine.unipotentHom χ) ≫
        M.genericIso.hom := by
  have h := SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy_hom_comp
    (Dynamic.isRepresentedBy_unipotent_baseChange (Spec.algebraMap R K)
      (Dynamic.Affine.isRepresentedBy_unipotentHom χ))
    (isRepresentedBy_generic M χ p hp hχ)
  have h' := congrArg (fun f => f ≫ M.genericIso.hom) h
  simpa only [genericIso, Category.assoc, Iso.inv_hom_id, Category.comp_id] using h'

variable [Smooth M.group.X.hom]

/-- The integral dynamic unipotent subgroup is smooth over the base. -/
theorem smooth_unipotentScheme : Smooth (Dynamic.Affine.unipotentScheme χ).X.hom :=
  (dynamicSmooth_ring R M.group χ _ (Dynamic.Affine.unipotentHom χ)).2.2
    (Dynamic.Affine.isRepresentedBy_unipotentHom χ)

/-- A smooth affine integral model of the supplied subgroup: the dynamic unipotent subgroup of
the integral cocharacter. -/
def model : IntegralModel R K P where
  group := Dynamic.Affine.unipotentScheme χ
  affine := by
    have : IsClosedImmersion (Dynamic.Affine.unipotentHom χ).hom.hom.left :=
      Dynamic.Affine.isClosedSubgroup_unipotentHom χ
    rw [← (Dynamic.Affine.unipotentHom χ).hom.hom.w]
    infer_instance
  flat := by
    have := smooth_unipotentScheme M χ
    infer_instance
  finiteType := by
    have := smooth_unipotentScheme M χ
    infer_instance
  genericIso := genericIso M χ p hp hχ

/-- The dynamic inclusion extends the supplied generic arrow. -/
def inclusion : (model M χ p hp hχ).Hom M p where
  hom := Dynamic.Affine.unipotentHom χ
  generic_comm := (genericIso_hom_comp M χ p hp hχ).symm

theorem isClosedSubgroup_inclusion : IsClosedSubgroup (inclusion M χ p hp hχ).hom :=
  Dynamic.Affine.isClosedSubgroup_unipotentHom χ

end DynamicUnipotent

section ValuedField

variable {F : Type u} [Field F] [ValuativeRel F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  (M : IntegralModel ↥𝒪[F] F G)

local instance dynamicUnipotentModelAffine : IsAffine M.group.X.left :=
  isAffine_of_isAffineHom M.group.X.hom

variable [IsAffine G.X.left] (χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group)

/-- The chosen generic dynamic unipotent subgroup of an integral cocharacter is presented by the
base-changed cocharacter. -/
theorem range_unipotentHom_genericCocharacter :
    SubgroupFunctor.range
        (Dynamic.Affine.unipotentHom (M.genericCocharacter χ) ≫ M.genericIso.inv) =
      Dynamic.unipotent (Dynamic.baseChangeCocharacter (Spec.algebraMap ↥𝒪[F] F) χ) :=
  ((Dynamic.Affine.isRepresentedBy_unipotentHom (M.genericCocharacter χ)).comp_iso
    M.genericIso.symm).2.trans (Dynamic.unipotent_eq_comap_of_iso _ M.genericIso).symm

end ValuedField

end Langlands.GroupScheme.IntegralModel
