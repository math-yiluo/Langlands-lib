import Langlands.Geometry.EtaleInverseImage
import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
import Mathlib.CategoryTheory.Sites.PreservesSheafification
import WeilConjectures.SixFunctors.Etale.UpperLowerStar.Defs

noncomputable section

namespace Langlands.Cohomology.EtaleBaseChangeFiniteLevel

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.Geometry Langlands.Geometry.EtaleInverseImage

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

universe u

variable (R : Type u) [CommRing R]

abbrev liftedCoefficients : ModuleCat.{u} R ⥤ AddCommGrpCat.{u + 1} :=
  forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u} ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}

private instance liftedCoefficients_hasSheafCompose
    {C : Type (u + 1)} [Category.{u} C] (J : GrothendieckTopology C)
    [J.HasSheafCompose (forget (ModuleCat.{u} R))] :
    J.HasSheafCompose (liftedCoefficients R) where
  isSheaf P hP := by
    apply (Presheaf.isSheaf_iff_isSheaf_comp J _ (forget AddCommGrpCat.{u + 1})).2
    rw [isSheaf_iff_isSheaf_of_type]
    change Presieve.IsSheaf J ((P ⋙ forget (ModuleCat.{u} R)) ⋙ uliftFunctor.{u + 1, u})
    rw [Presieve.isSheaf_comp_uliftFunctor_iff]
    exact (isSheaf_iff_isSheaf_of_type J _).1 (GrothendieckTopology.HasSheafCompose.isSheaf _ hP)

abbrev liftModuleSheaf (X : Scheme.{u}) :=
  sheafCompose X.smallEtaleTopology (liftedCoefficients R)

variable {X Z : Scheme.{u}} (g : Z ⟶ X)

private instance : Z.smallEtaleTopology.PreservesSheafification (liftedCoefficients R) where
  le := by
    intro P Q α hα
    change Z.smallEtaleTopology.W (Functor.whiskerRight α (liftedCoefficients R))
    have hI := hα.isLocallyInjective
    have hS := hα.isLocallySurjective
    have : Presheaf.IsLocallyInjective Z.smallEtaleTopology
        (Functor.whiskerRight α (liftedCoefficients R)) := {
      equalizerSieve_mem {U} x y h := by
        rcases x with ⟨x⟩
        rcases y with ⟨y⟩
        have h' : (ULift.up (α.app U x) : ULift.{u + 1} _) = ULift.up (α.app U y) := h
        refine Z.smallEtaleTopology.superset_covering ?_
          (Presheaf.equalizerSieve_mem Z.smallEtaleTopology α x y (congrArg ULift.down h'))
        intro V v hv
        exact congrArg ULift.up hv }
    have : Presheaf.IsLocallySurjective Z.smallEtaleTopology
        (Functor.whiskerRight α (liftedCoefficients R)) := {
      imageSieve_mem {U} s := by
        rcases s with ⟨s⟩
        refine Z.smallEtaleTopology.superset_covering ?_
          (Presheaf.imageSieve_mem Z.smallEtaleTopology α s)
        rintro V v ⟨t, ht⟩
        exact ⟨ULift.up t, congrArg ULift.up ht⟩ }
    exact Z.smallEtaleTopology.W_of_isLocallyBijective _

private lemma liftedCoefficients_preservesAffineColimits (V : Z.Etaleᵒᵖ) :
    PreservesColimitsOfShape (CostructuredArrow (affineSiteMap g).op V) (liftedCoefficients R) :=
  preservesColimitsOfShape_of_equiv (equivSmallModel.{u} _).symm _

private instance (P : X.AffineEtaleᵒᵖ ⥤ ModuleCat.{u} R) (V : Z.Etaleᵒᵖ) :
    (liftedCoefficients R).PreservesPointwiseLeftKanExtensionAt P (affineSiteMap g).op V := by
  have h := (liftedCoefficients_preservesAffineColimits R g V).preservesColimit
    (K := CostructuredArrow.proj (affineSiteMap g).op V ⋙ P)
  exact @Functor.preservesPointwiseLeftKanExtensionAtOfPreservesColimit
    _ _ _ _ _ _ _ _ (liftedCoefficients R) P (affineSiteMap g).op V h

private instance (P : X.AffineEtaleᵒᵖ ⥤ ModuleCat.{u} R) :
    (liftedCoefficients R).PreservesLeftKanExtension P (affineSiteMap g).op := by
  apply Functor.preservesPointwiseLKEOfHasPointwiseAndPreservesPointwise

private abbrev affineRestriction (X : Scheme.{u}) (A : Type*) [Category* A] :=
  (Scheme.AffineEtale.Spec X).sheafPushforwardContinuous A
    (Scheme.AffineEtale.topology X) X.smallEtaleTopology

private lemma inverseImage_unit_affine
    (B : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) :
    (affineRestriction X (ModuleCat.{u} R)).map ((inverseImageAdjunction g R).unit.app B) =
      (affineAdjunction g R).unit.app ((affineRestriction X (ModuleCat.{u} R)).obj B) := by
  let e := Scheme.AffineEtale.sheafEquiv X (ModuleCat.{u} R)
  let η := (affineAdjunction g R).unit.app (e.inverse.obj B)
  change e.inverse.map ((inverseImageAdjunction g R).unit.app B) = η
  let G := (EtaleDirectImage.directImage g (ModuleCat.{u} R)).obj ((inverseImage g R).obj B)
  change e.inverse.map ((e.counitInv.app B ≫ e.functor.map η) ≫ e.counit.app G) = η
  rw [Functor.map_comp, Functor.map_comp, ← e.unit_app_inverse]
  have hn := e.unit_naturality η
  change e.unit.app (e.inverse.obj B) ≫ e.inverse.map (e.functor.map η) =
    η ≫ e.unit.app (e.inverse.obj G) at hn
  rw [hn, Category.assoc, e.unit_inverse_comp]
  exact Category.comp_id _

private lemma inverseImage_unit_affine_app
    (B : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) (V : X.AffineEtaleᵒᵖ) :
    ((inverseImageAdjunction g R).unit.app B).hom.app ((Scheme.AffineEtale.Spec X).op.obj V) =
      ((affineSiteMap g).op.lanUnit.app ((Scheme.AffineEtale.Spec X).op ⋙ B.obj)).app V ≫
        (toSheafify Z.smallEtaleTopology
          ((affineSiteMap g).op.lan.obj ((Scheme.AffineEtale.Spec X).op ⋙ B.obj))).app
            ((affineSiteMap g).op.obj V) := by
  exact congrArg (fun a => a.hom.app V) (inverseImage_unit_affine R g B)

/-- The comparison from abelian inverse image to the lifted module inverse image,
induced by the module inverse-image unit. -/
def liftInverseImageComparison (B : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) :
    (Etale.upperStar AddCommGrpCat.{u + 1} g).obj ((liftModuleSheaf R X).obj B) ⟶
      (liftModuleSheaf R Z).obj ((inverseImage g R).obj B) :=
  ((Etale.upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} g).homEquiv _ _).symm
    ((liftModuleSheaf R X).map ((inverseImageAdjunction g R).unit.app B))

@[reassoc]
lemma liftInverseImageComparison_unit (B : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) :
    (Etale.upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} g).unit.app
        ((liftModuleSheaf R X).obj B) ≫
      (Etale.lowerStar AddCommGrpCat.{u + 1} g).map (liftInverseImageComparison R g B) =
        (liftModuleSheaf R X).map ((inverseImageAdjunction g R).unit.app B) := by
  let e := (Etale.upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} g).homEquiv
    ((liftModuleSheaf R X).obj B) ((liftModuleSheaf R Z).obj ((inverseImage g R).obj B))
  exact e.apply_symm_apply ((liftModuleSheaf R X).map ((inverseImageAdjunction g R).unit.app B))

instance (B : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) :
    IsIso (liftInverseImageComparison R g B) := by
  apply isIso_of_coyoneda_map_bijective
  intro H
  let Φ := liftedCoefficients R
  let L := (affineSiteMap g).op
  let P := (Scheme.AffineEtale.Spec X).op ⋙ B.obj
  let K := L.lan.obj P
  let a := sheafificationAdjunction Z.smallEtaleTopology AddCommGrpCat.{u + 1}
  let δ := (sheafComposeNatIso Z.smallEtaleTopology Φ
    (sheafificationAdjunction Z.smallEtaleTopology (ModuleCat.{u} R)) a).app K
  let kanUnit : P ⋙ Φ ⟶ L ⋙ (K ⋙ Φ) :=
    Functor.whiskerRight (L.lanUnit.app P) Φ ≫ (Functor.associator _ _ _).hom
  have : K.IsLeftKanExtension (L.lanUnit.app P) := inferInstance
  have : (K ⋙ Φ).IsLeftKanExtension kanUnit :=
    Functor.PreservesLeftKanExtension.preserves K (L.lanUnit.app P)
  let e₁ : ((_ : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1}) ⟶ H) ≃ (K ⋙ Φ ⟶ H.obj) :=
    (Iso.homCongr δ.symm (Iso.refl H)).trans (a.homEquiv (K ⋙ Φ) H)
  let e₂ := Functor.homEquivOfIsLeftKanExtension (K ⋙ Φ) kanUnit H.obj
  let res := affineRestriction X AddCommGrpCat.{u + 1}
  let e₃ : ((liftModuleSheaf R X).obj B ⟶ (Etale.lowerStar AddCommGrpCat.{u + 1} g).obj H) ≃
      (P ⋙ Φ ⟶ L ⋙ H.obj) :=
    (Functor.FullyFaithful.ofFullyFaithful res).homEquiv.trans
      (fullyFaithfulSheafToPresheaf (Scheme.AffineEtale.topology X) AddCommGrpCat.{u + 1}).homEquiv
  let e₄ := (Etale.upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} g).homEquiv
    ((liftModuleSheaf R X).obj B) H
  convert (e₁.trans (e₂.trans (e₃.symm.trans e₄.symm))).bijective using 1
  funext k
  apply e₄.injective
  change e₄ (liftInverseImageComparison R g B ≫ k) = e₄ (e₄.symm (e₃.symm (e₂ (e₁ k))))
  rw [Equiv.apply_symm_apply]
  apply e₃.injective
  rw [Equiv.apply_symm_apply]
  change e₃ ((Etale.upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} g).homEquiv _ _
    (liftInverseImageComparison R g B ≫ k)) = _
  rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
    liftInverseImageComparison_unit]
  ext1
  funext V
  change Φ.map (((inverseImageAdjunction g R).unit.app B).hom.app
      ((Scheme.AffineEtale.Spec X).op.obj V)) ≫ k.hom.app (L.obj V) =
    Φ.map ((L.lanUnit.app P).app V) ≫
      (a.unit.app (K ⋙ Φ)).app (L.obj V) ≫ δ.hom.hom.app (L.obj V) ≫ k.hom.app (L.obj V)
  have hδ := congrArg (fun α => α.app (L.obj V))
    (sheafComposeNatTrans_fac Z.smallEtaleTopology Φ
      (sheafificationAdjunction Z.smallEtaleTopology (ModuleCat.{u} R)) a K)
  change (a.unit.app (K ⋙ Φ)).app (L.obj V) ≫ δ.hom.hom.app (L.obj V) =
    Φ.map ((toSheafify Z.smallEtaleTopology K).app (L.obj V)) at hδ
  rw [inverseImage_unit_affine_app, Functor.map_comp, Category.assoc, ← hδ, Category.assoc]

end Langlands.Cohomology.EtaleBaseChangeFiniteLevel
