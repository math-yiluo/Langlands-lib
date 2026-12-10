import Langlands.Geometry.EtaleCoefficientUniverseLiftInverseImage
import Mathlib.CategoryTheory.Adjunction.Mates

/-! # Adjunction unit for the étale coefficient universe lift -/

open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry.Etale

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Geometry.EtaleCoefficientUniverseLift

open EtaleDirectImage EtaleInverseImage

private theorem sheafPullback_unit_app
    {C D A : Type*} [Category* C] [Category* D] [Category* A]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} (G : C ⥤ D)
    [G.IsContinuous J K] [HasWeakSheafify K A]
    [∀ (F : Cᵒᵖ ⥤ A), G.op.HasLeftKanExtension F]
    (M : Sheaf J A) (V : Cᵒᵖ) :
    ((Functor.sheafPullbackConstruction.sheafAdjunctionContinuous G A J K).unit.app M).hom.app V =
      (G.op.leftKanExtensionUnit M.obj).app V ≫
        (toSheafify K (G.op.leftKanExtension M.obj)).app (G.op.obj V) := by
  change ((sheafToPresheaf J A).map
    ((Functor.sheafPullbackConstruction.sheafAdjunctionContinuous G A J K).unit.app M)).app V = _
  simp only [Functor.sheafPullbackConstruction.sheafAdjunctionContinuous,
    Adjunction.map_restrictFullyFaithful_unit_app, Iso.refl_hom, NatTrans.id_app,
    Adjunction.comp_unit_app, Functor.lanAdjunction_unit]
  let B := sheafToPresheaf K A ⋙ (Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ A).obj G.op
  let N := (Functor.sheafPullbackConstruction.sheafPullback G A J K).obj M
  change ((_ ≫ _) ≫ B.map (𝟙 N) ≫ 𝟙 (B.obj N)).app V = _
  rw [B.map_id, Category.id_comp, Category.comp_id]
  rfl

private theorem restricted_unit_of_equivalence
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (e : D ≌ C) {L : D ⥤ E} (G : E ⥤ C) (a : L ⊣ G ⋙ e.inverse)
    (i : (G ⋙ e.inverse) ⋙ e.functor ≅ G)
    (hi : ∀ N, i.hom.app N = e.counit.app (G.obj N)) (M : C) :
    e.inverse.map (((e.symm.toAdjunction.comp a).ofNatIsoRight i).unit.app M) =
      a.unit.app (e.inverse.obj M) := by
  rw [Adjunction.ofNatIsoRight_unit, NatTrans.comp_app, Functor.whiskerLeft_app,
    Adjunction.comp_unit_app, hi]
  simp only [Functor.map_comp, Category.assoc]
  let S := e.inverse.obj M
  let T := G.obj (L.obj S)
  let n : S ⟶ e.inverse.obj T := a.unit.app S
  change e.inverse.map (e.counitInv.app M) ≫
      e.inverse.map (e.functor.map n) ≫ e.inverse.map (e.counit.app T) = n
  have hn : e.unit.app S ≫ e.inverse.map (e.functor.map n) =
      n ≫ e.unit.app (e.inverse.obj T) := e.unit_naturality n
  rw [← e.unit_app_inverse, ← Category.assoc, hn, Category.assoc]
  exact congrArg (n ≫ ·) (e.unit_inverse_comp T) |>.trans (Category.comp_id _)

variable (R : Type u) [CommRing R]
variable {X Z : Scheme.{u}} (f : Z ⟶ X)

set_option maxHeartbeats 600000 in
private theorem inverseImage_unit_affine
    (M : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) :
    (Scheme.AffineEtale.sheafEquiv X (ModuleCat.{u} R)).inverse.map
        ((inverseImageAdjunction f R).unit.app M) =
      (affineAdjunction f R).unit.app
        ((Scheme.AffineEtale.sheafEquiv X (ModuleCat.{u} R)).inverse.obj M) := by
  refine restricted_unit_of_equivalence (Scheme.AffineEtale.sheafEquiv X (ModuleCat.{u} R))
    (directImage f (ModuleCat.{u} R)) (affineAdjunction f R) (directImageFromAffineIso f R) ?_ M
  intro N
  simp only [directImageFromAffineIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    Functor.rightUnitor_hom_app, Category.id_comp]
  exact Category.comp_id _

private theorem liftInverseImage_unit_affine
    (M : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} (LiftRing R))) :
    (affineSheafEquivLift R X).inverse.map ((liftInverseImageAdjunction R f).unit.app M) =
      (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (affineSiteMap f)
        (ModuleCat.{u + 1} (LiftRing R)) (Scheme.AffineEtale.topology X)
        Z.smallEtaleTopology).unit.app ((affineSheafEquivLift R X).inverse.obj M) := by
  let e := affineSheafEquivLift R X
  let G := Etale.lowerStar (ModuleCat.{u + 1} (LiftRing R)) f
  let a := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (affineSiteMap f)
    (ModuleCat.{u + 1} (LiftRing R)) (Scheme.AffineEtale.topology X) Z.smallEtaleTopology
  refine restricted_unit_of_equivalence e G a (liftDirectImageFromAffineIso R f) ?_ M
  intro N
  simp only [liftDirectImageFromAffineIso, Functor.isoWhiskerRight_refl,
    Iso.trans_hom, NatTrans.comp_app, Functor.associator_hom_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Functor.rightUnitor_hom_app, Category.id_comp]
  rfl

set_option maxHeartbeats 700000 in
private theorem inverseImageLiftIso_unit (M : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) :
    (sheafLift R X).map ((inverseImageAdjunction f R).unit.app M) ≫
        (Etale.lowerStar (ModuleCat.{u + 1} (LiftRing R)) f).map
          ((inverseImageLiftIso R f).hom.app M) =
      (liftInverseImageAdjunction R f).unit.app ((sheafLift R X).obj M) := by
  let e := affineSheafEquivLift R X
  let i := (Scheme.AffineEtale.sheafEquiv X (ModuleCat.{u} R)).inverse
  let L := affineSiteMap f
  let H := coefficientLift R
  let J := Scheme.AffineEtale.topology X
  let K := Z.smallEtaleTopology
  let A := ModuleCat.{u} R
  let B := ModuleCat.{u + 1} (LiftRing R)
  let N := i.obj M
  let N' := e.inverse.obj ((sheafLift R X).obj M)
  apply e.inverse.map_injective
  rw [Functor.map_comp, liftInverseImage_unit_affine]
  change (sheafCompose J H).map (i.map ((inverseImageAdjunction f R).unit.app M)) ≫ _ = _
  rw [inverseImage_unit_affine]
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  change H.map
      (((Functor.sheafPullbackConstruction.sheafAdjunctionContinuous L A J K).unit.app N).hom.app V) ≫
        ((inverseImageLiftIso R f).hom.app M).hom.app (L.op.obj V) =
      (((Functor.sheafPullbackConstruction.sheafAdjunctionContinuous L B J K).unit.app N').hom.app V)
  rw [sheafPullback_unit_app, sheafPullback_unit_app]
  let U := L.op.obj V
  let P := L.op.leftKanExtension N.obj
  let s := sheafifyComposeIso K H P
  let k := Functor.leftKanExtensionCompIsoOfPreserves H N.obj L.op
  change H.map ((L.op.leftKanExtensionUnit N.obj).app V ≫ (toSheafify K P).app U) ≫
      (s.inv.app U ≫ (sheafifyMap K k.hom).app U) =
    (L.op.leftKanExtensionUnit (N.obj ⋙ H)).app V ≫
      (toSheafify K (L.op.leftKanExtension (N.obj ⋙ H))).app U
  have hs : H.map ((toSheafify K P).app U) ≫ s.inv.app U =
      (toSheafify K (P ⋙ H)).app U :=
    congr_app (sheafComposeIso_inv_fac K H P) U
  have hk : k.hom.app U ≫ (toSheafify K (L.op.leftKanExtension (N.obj ⋙ H))).app U =
      (toSheafify K (P ⋙ H)).app U ≫ (sheafifyMap K k.hom).app U :=
    congr_app (toSheafify_naturality K k.hom) U
  rw [H.map_comp, Category.assoc, ← Category.assoc _ (s.inv.app U), hs, ← hk,
    ← Category.assoc, Functor.leftKanExtensionCompIsoOfPreserves_hom_fac_app]

/-- The unit of the geometric inverse image is preserved by the coefficient lift,
using the canonical comparison to the lifted inverse image. -/
theorem inverseImageLiftUpperStarIso_unit (M : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) :
    (sheafLift R X).map ((inverseImageAdjunction f R).unit.app M) ≫
        (Etale.lowerStar (ModuleCat.{u + 1} (LiftRing R)) f).map
          ((inverseImageLiftUpperStarIso R f).hom.app M) =
      (Etale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} (LiftRing R)) f).unit.app
        ((sheafLift R X).obj M) := by
  let G := Etale.lowerStar (ModuleCat.{u + 1} (LiftRing R)) f
  change _ ≫ G.map ((inverseImageLiftIso R f).hom.app M ≫
    (liftInverseImageIsoUpperStar R f).hom.app ((sheafLift R X).obj M)) = _
  rw [G.map_comp, ← Category.assoc, inverseImageLiftIso_unit]
  exact Adjunction.unit_leftAdjointUniq_hom_app (liftInverseImageAdjunction R f)
    (Etale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} (LiftRing R)) f) _

/-- The pullback square for the coefficient lift, with the comparison directed from the
pullback of a lifted sheaf to the lift of its pullback. -/
noncomputable def liftComparisonSquare :
    TwoSquare (sheafLift R X) (inverseImage f R)
      (Etale.upperStar (ModuleCat.{u + 1} (LiftRing R)) f) (sheafLift R Z) :=
  (inverseImageLiftUpperStarIso R f).inv

set_option maxHeartbeats 600000 in
/-- The mate of the pullback comparison is the identity on the common functor
obtained from direct image and lifting coefficients. -/
theorem mate_liftComparisonSquare :
    mateEquiv (inverseImageAdjunction f R)
        (Etale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} (LiftRing R)) f)
        (liftComparisonSquare R f) =
      𝟙 (directImage f (ModuleCat.{u} R) ⋙ sheafLift R X) := by
  let a := inverseImageAdjunction f R
  let b := Etale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} (LiftRing R)) f
  let G := Etale.lowerStar (ModuleCat.{u + 1} (LiftRing R)) f
  let c : TwoSquare (directImage f (ModuleCat.{u} R)) (sheafLift R Z) (sheafLift R X) G := 𝟙 _
  change mateEquiv a b (liftComparisonSquare R f) = c
  apply (mateEquiv a b).symm.injective
  rw [(mateEquiv a b).symm_apply_apply]
  apply NatTrans.ext
  funext M
  apply (b.homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  have hc := (unit_mateEquiv_symm a b c M).symm
  change b.unit.app ((sheafLift R X).obj M) ≫ G.map (((mateEquiv a b).symm c).app M) =
    (sheafLift R X).map (a.unit.app M) ≫ 𝟙 _ at hc
  rw [hc, Category.comp_id]
  change b.unit.app ((sheafLift R X).obj M) ≫
      G.map ((inverseImageLiftUpperStarIso R f).inv.app M) = _
  rw [← inverseImageLiftUpperStarIso_unit, Category.assoc, ← G.map_comp, Iso.hom_inv_id_app]
  rw [G.map_id]
  exact Category.comp_id _

end Langlands.Geometry.EtaleCoefficientUniverseLift
