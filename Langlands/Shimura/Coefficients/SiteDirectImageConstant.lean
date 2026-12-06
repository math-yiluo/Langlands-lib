import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.CoverLifting
import Mathlib.Algebra.Category.ModuleCat.Basic

/-! # Constants under restriction along a cocontinuous functor -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.Coefficients.SiteInverseImage

variable {C D : Type*} [Category* C] [Category* D]
  {J : GrothendieckTopology C} {S : GrothendieckTopology D} (F : C ⥤ D)
  [F.IsContinuous J S] [F.IsCocontinuous J S] [F.IsLeftAdjoint] (R : Type u) [CommRing R]

set_option hygiene false in
local notation "Mod" => ModuleCat.{u} R

variable [HasWeakSheafify J Mod] [HasWeakSheafify S Mod]

private instance directImageConstant_pointwiseRightKanExtension (P : Cᵒᵖ ⥤ Mod) :
    F.op.HasPointwiseRightKanExtension P := fun U => by
  have : F.op.IsRightAdjoint := inferInstance
  have : HasInitial (StructuredArrow U F.op) :=
    isRightAdjoint_iff_hasInitial_structuredArrow.mp inferInstance U
  exact hasLimit_of_domain_hasInitial

/-- Direct image along a continuous and cocontinuous functor carries the
constant module sheaf to the constant module sheaf. -/
def directImageConstantIso :
    constantSheaf S Mod ⋙ F.sheafPushforwardContinuous Mod J S ≅ constantSheaf J Mod :=
  Functor.isoWhiskerLeft (Functor.const Dᵒᵖ)
    (F.pushforwardContinuousSheafificationCompatibility Mod J S).symm ≪≫
    Functor.isoWhiskerRight (Functor.constCompWhiskeringLeftIso Cᵒᵖ F.op) (presheafToSheaf J Mod)

/-- The constant sheaf comparison carries the restricted constant presheaf
unit to the new unit. -/
@[reassoc]
theorem directImageConstantIso_hom_toSheafify (M : Mod) :
    Functor.whiskerLeft F.op (toSheafify S ((Functor.const Dᵒᵖ).obj M)) ≫
        ((directImageConstantIso F R).hom.app M).hom =
      toSheafify J ((Functor.const Cᵒᵖ).obj M) := by
  let e := F.pushforwardContinuousSheafificationCompatibility Mod J S
  let c := (Functor.constCompWhiskeringLeftIso Cᵒᵖ F.op).hom.app M
  have h := F.toSheafify_pullbackSheafificationCompatibility Mod J S ((Functor.const Dᵒᵖ).obj M)
  change Functor.whiskerLeft F.op (toSheafify S _) ≫
    ((e.inv.app _).hom ≫ ((presheafToSheaf J Mod).map c).hom) = _
  rw [← h, Category.assoc]
  erw [← ObjectProperty.FullSubcategory.comp_hom_assoc, Iso.hom_inv_id_app]
  erw [Category.id_comp]
  rw [← toSheafify_naturality]
  apply NatTrans.ext
  funext U
  exact Category.id_comp _

end Langlands.Shimura.Coefficients.SiteInverseImage
