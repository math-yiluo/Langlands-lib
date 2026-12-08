import Langlands.Geometry.EtaleAbsoluteFrobeniusCohomology
import Langlands.Geometry.EtaleInverseImageSquareLaws

/-! # Naturality of the absolute Frobenius identification on étale sheaves -/

noncomputable section

namespace Langlands.Geometry.EtaleAbsoluteFrobenius

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open EtaleDirectImage EtaleInverseImage EtaleDerivedSections
open Langlands.Shimura.Coefficients

universe u

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {X Y : Scheme.{u}} {p : ℕ} (hp : p.Prime)
variable (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0) (n : ℕ) (f : Y ⟶ X)

local notation "a" => X.iterateFrobenius hp hX n
local notation "b" => Y.iterateFrobenius hp hY n
local notation "hf" => (Scheme.comp_iterateFrobenius hp f hX hY n).symm
local notation "pb" => etaleObjectPullback

private theorem etaleObjectPullbackCongr_refl :
    etaleObjectPullbackCongr (rfl : f = f) = Iso.refl _ := by
  apply Iso.ext
  apply NatTrans.ext
  funext U
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext <;>
    simp only [etaleObjectPullbackCongr_hom_fst, etaleObjectPullbackCongr_hom_snd] <;>
    exact (Category.id_comp _).symm

private theorem etaleObjectPullbackCongr_symm {g g' : Y ⟶ X} (h : g = g') :
    (etaleObjectPullbackCongr h).symm = etaleObjectPullbackCongr h.symm := by
  subst g'
  rw [etaleObjectPullbackCongr_refl]
  rfl

private theorem etaleObjectPullbackComp_eq_hom {Z : Scheme.{u}} (g : Z ⟶ Y)
    {k : Z ⟶ X} (hk : k = g ≫ f) :
    (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) g f k hk).hom =
      (etaleObjectPullbackCongr hk).hom ≫ (etaleObjectPullbackComp f g).hom := by
  subst k
  rw [etaleObjectPullbackCongr_refl, Iso.refl_hom, Category.id_comp]
  rfl

private theorem etaleObjectPullbackComp_eq_inv {Z : Scheme.{u}} (g : Z ⟶ Y)
    {k : Z ⟶ X} (hk : k = g ≫ f) :
    (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) g f k hk).inv =
      (etaleObjectPullbackComp f g).inv ≫ (etaleObjectPullbackCongr hk).inv := by
  have h : MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) g f k hk =
      etaleObjectPullbackCongr hk ≪≫ etaleObjectPullbackComp f g :=
    Iso.ext (etaleObjectPullbackComp_eq_hom f g hk)
  rw [h, Iso.trans_inv]

private theorem etaleObjectPullbackComp_target_app (U : X.Etale) :
    (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) f (𝟙 X)
        f (Category.comp_id f).symm).hom.app U =
      (pb f).map ((etaleObjectPullbackId X).inv.app U) := by
  have h := etaleObjectPullbackComp_id_target f U
  have hs := congrArg (fun e => e.hom.app U) (etaleObjectPullbackCongr_symm (Category.comp_id f))
  rw [etaleObjectPullbackComp_eq_hom, NatTrans.comp_app]
  apply (cancel_mono ((pb f).map ((etaleObjectPullbackId X).hom.app U))).mp
  rw [Category.assoc, h]
  calc
    _ = (etaleObjectPullbackCongr (Category.comp_id f)).inv.app U ≫
        (etaleObjectPullbackCongr (Category.comp_id f)).hom.app U :=
      congrArg (fun k => k ≫ (etaleObjectPullbackCongr (Category.comp_id f)).hom.app U) hs.symm
    _ = 𝟙 _ := Iso.inv_hom_id_app _ _
    _ = _ := by
      rw [← (pb f).map_comp, Iso.inv_hom_id_app, (pb f).map_id]
      rfl

private theorem etaleObjectPullbackComp_source_app (U : X.Etale) :
    (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) (𝟙 Y) f
        f (Category.id_comp f).symm).hom.app U =
      (etaleObjectPullbackId Y).inv.app ((pb f).obj U) := by
  have h := etaleObjectPullbackComp_id_source f U
  have hs := congrArg (fun e => e.hom.app U) (etaleObjectPullbackCongr_symm (Category.id_comp f))
  rw [etaleObjectPullbackComp_eq_hom, NatTrans.comp_app]
  apply (cancel_mono ((etaleObjectPullbackId Y).hom.app ((pb f).obj U))).mp
  rw [Category.assoc, h]
  calc
    _ = (etaleObjectPullbackCongr (Category.id_comp f)).inv.app U ≫
        (etaleObjectPullbackCongr (Category.id_comp f)).hom.app U :=
      congrArg (fun k => k ≫ (etaleObjectPullbackCongr (Category.id_comp f)).hom.app U) hs.symm
    _ = 𝟙 _ := Iso.inv_hom_id_app _ _
    _ = (etaleObjectPullbackId Y).inv.app ((pb f).obj U) ≫
        (etaleObjectPullbackId Y).hom.app ((pb f).obj U) :=
      (Iso.inv_hom_id_app (etaleObjectPullbackId Y) ((pb f).obj U)).symm

private def siteFrobeniusFromIdentity {Z : Scheme.{u}} (hZ : (p : Γ(Z, ⊤)) = 0) :
    𝟭 Z.Etale ≅ pb (Z.iterateFrobenius hp hZ n) :=
  (etaleObjectPullbackId Z).symm ≪≫ Etale.overPullbackIterateFrobeniusIso hp hZ n

private theorem siteFrobeniusFromIdentity_naturality (U : X.Etale) :
    (pb f).map ((siteFrobeniusFromIdentity hp n hX).hom.app U) ≫
        (etaleObjectPullbackComp a f).inv.app U ≫ (etaleObjectPullbackCongr hf).inv.app U =
      (siteFrobeniusFromIdentity hp n hY).hom.app ((pb f).obj U) ≫
        (etaleObjectPullbackComp f b).inv.app U := by
  have h := Etale.overPullbackIterateFrobeniusIso_naturality hp hY n hX f U
  rw [etaleObjectPullbackComp_target_app, etaleObjectPullbackComp_source_app,
    etaleObjectPullbackComp_eq_inv] at h
  simpa only [siteFrobeniusFromIdentity, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    (pb f).map_comp, Category.assoc, etaleObjectPullbackComp] using h

variable (R : Type u) [CommRing R]

local notation "D[" g "]" => directImage g (ModuleCat R)
local notation "I[" g "]" => inverseImage g R
local notation "adj[" g "]" => inverseImageAdjunction g R

/-- The absolute Frobenius identification on direct image is induced by the
relative Frobenius isomorphisms of the étale objects. -/
def directImageIterateFrobeniusIso {Z : Scheme.{u}} (hZ : (p : Γ(Z, ⊤)) = 0) :
    D[Z.iterateFrobenius hp hZ n] ≅ 𝟭 (ModuleSheaf Z R) := by
  let e : pb (Z.iterateFrobenius hp hZ n) ≅ pb (𝟙 Z) :=
    (Etale.overPullbackIterateFrobeniusIso hp hZ n).symm
  exact Functor.sheafPushforwardContinuousIso e
    (ModuleCat.{u} R) Z.smallEtaleTopology Z.smallEtaleTopology ≪≫
      directImageId (ModuleCat.{u} R) Z

private theorem directImageIterateFrobeniusIso_hom_app {Z : Scheme.{u}} (hZ : (p : Γ(Z, ⊤)) = 0)
    (G : ModuleSheaf Z R) (U : Z.Etaleᵒᵖ) :
    ((directImageIterateFrobeniusIso hp n R hZ).hom.app G).hom.app U =
      G.obj.map ((siteFrobeniusFromIdentity hp n hZ).hom.app U.unop).op := by
  simp only [directImageIterateFrobeniusIso, siteFrobeniusFromIdentity, directImageId,
    Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, ObjectProperty.FullSubcategory.comp_hom,
    Functor.sheafPushforwardContinuousIso, Functor.sheafPushforwardContinuousId']
  change G.obj.map ((Etale.overPullbackIterateFrobeniusIso hp hZ n).hom.app U.unop).op ≫
      G.obj.map ((etaleObjectPullbackId Z).inv.app U.unop).op ≫ 𝟙 _ = _
  rw [Category.comp_id, ← G.obj.map_comp, ← op_comp]

private theorem directImageFrobenius_naturality :
    (directImageCongr (ModuleCat.{u} R) hf).hom ≫ (directImageComp (ModuleCat.{u} R) a f).inv ≫
        whiskerLeft D[f] (directImageIterateFrobeniusIso hp n R hX).hom ≫ D[f].rightUnitor.hom =
      (directImageComp (ModuleCat.{u} R) f b).inv ≫
        whiskerRight (directImageIterateFrobeniusIso hp n R hY).hom D[f] ≫ D[f].leftUnitor.hom := by
  apply NatTrans.ext
  funext G
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  change G.obj.map ((etaleObjectPullbackCongr hf).inv.app U.unop).op ≫
      G.obj.map ((etaleObjectPullbackComp a f).inv.app U.unop).op ≫
      (((directImageIterateFrobeniusIso hp n R hX).hom.app (D[f].obj G)).hom.app U) ≫ 𝟙 _ =
    G.obj.map ((etaleObjectPullbackComp f b).inv.app U.unop).op ≫
      (((directImageIterateFrobeniusIso hp n R hY).hom.app G).hom.app ((pb f).op.obj U)) ≫ 𝟙 _
  simp only [Category.comp_id, directImageIterateFrobeniusIso_hom_app]
  change _ ≫ _ ≫ G.obj.map ((pb f).map ((siteFrobeniusFromIdentity hp n hX).hom.app U.unop)).op = _
  simp only [← G.obj.map_comp, ← op_comp]
  exact congrArg (fun m => G.obj.map m.op)
    ((Category.assoc _ _ _).trans (siteFrobeniusFromIdentity_naturality hp hX hY n f U.unop))

private theorem conjugate_inverseImageFrobeniusIso {Z : Scheme.{u}} (hZ : (p : Γ(Z, ⊤)) = 0) :
    conjugateEquiv Adjunction.id adj[Z.iterateFrobenius hp hZ n]
      (inverseImageFrobeniusIso hp hZ n R).hom =
        (directImageIterateFrobeniusIso hp n R hZ).inv := by
  exact congrArg Iso.hom
    (Equiv.apply_symm_apply (conjugateIsoEquiv Adjunction.id adj[Z.iterateFrobenius hp hZ n])
      (directImageIterateFrobeniusIso hp n R hZ).symm)

/-- The absolute Frobenius coefficient identification commutes with geometric
pullback along any map of schemes of the same characteristic. -/
theorem inverseImageFrobeniusIso_naturality (G : ModuleSheaf X R) :
    (inverseImageSquare R f a b f hf).hom.app G ≫
        I[f].map ((inverseImageFrobeniusIso hp hX n R).hom.app G) =
      (inverseImageFrobeniusIso hp hY n R).hom.app (I[f].obj G) := by
  let eX := inverseImageFrobeniusIso hp hX n R
  let eY := inverseImageFrobeniusIso hp hY n R
  have h : (inverseImageComp R a f).hom ≫ (inverseImageCongr R hf).inv ≫
        (inverseImageComp R f b).inv ≫ whiskerLeft I[f] eY.hom ≫ I[f].rightUnitor.hom =
      whiskerRight eX.hom I[f] ≫ I[f].leftUnitor.hom := by
    apply (conjugateEquiv adj[f] (adj[a].comp adj[f])).injective
    rw [← conjugateEquiv_comp _ adj[f ≫ a], ← conjugateEquiv_comp _ adj[b ≫ f],
      ← conjugateEquiv_comp _ (adj[f].comp adj[b]),
      ← conjugateEquiv_comp _ (adj[f].comp Adjunction.id),
      ← conjugateEquiv_comp _ (Adjunction.id.comp adj[f])]
    have hc₂ : conjugateEquiv ((adj[f]).comp adj[b]) adj[b ≫ f]
          (inverseImageComp R f b).inv =
        (directImageComp (ModuleCat.{u} R) f b).hom :=
      congrArg Iso.inv (Iso.ext (conjugate_inverseImageComp R f b) :
        conjugateIsoEquiv adj[b ≫ f] ((adj[f]).comp adj[b]) (inverseImageComp R f b) =
          (directImageComp (ModuleCat.{u} R) f b).symm)
    have hc₃ : conjugateEquiv adj[b ≫ f] adj[f ≫ a] (inverseImageCongr R hf).inv =
        (directImageCongr (ModuleCat.{u} R) hf).hom :=
      congrArg Iso.inv (Iso.ext (conjugate_inverseImageCongr R hf) :
        conjugateIsoEquiv adj[f ≫ a] adj[b ≫ f] (inverseImageCongr R hf) =
          (directImageCongr (ModuleCat.{u} R) hf).symm)
    rw [conjugateEquiv_rightUnitor_hom, conjugateEquiv_whiskerLeft,
      show eY.hom = (inverseImageFrobeniusIso hp hY n R).hom from rfl,
      conjugate_inverseImageFrobeniusIso, hc₂, hc₃, conjugate_inverseImageComp,
      conjugateEquiv_leftUnitor_hom, conjugateEquiv_whiskerRight,
      show eX.hom = (inverseImageFrobeniusIso hp hX n R).hom from rfl,
      conjugate_inverseImageFrobeniusIso]
    apply NatTrans.ext
    funext G
    have hn := congrArg (fun t => t.app G) (directImageFrobenius_naturality hp hX hY n f R)
    simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app,
      leftUnitor_hom_app, rightUnitor_hom_app, leftUnitor_inv_app, rightUnitor_inv_app, Category.assoc]
      at hn ⊢
    let c := (directImageIterateFrobeniusIso hp n R hX).hom.app (D[f].obj G)
    let d := D[f].map ((directImageIterateFrobeniusIso hp n R hY).hom.app G)
    have hc : c ≫ 𝟙 (D[f].obj G) = c := Category.comp_id _
    have hd : d ≫ 𝟙 (D[f].obj G) = d := Category.comp_id _
    dsimp only [c, d] at hc hd
    rw [hc, hd] at hn
    erw [Category.id_comp, Category.id_comp]
    apply (cancel_mono c).mp
    simp only [c, Category.assoc]
    rw [hn, Iso.hom_inv_id_app_assoc,
      ← D[f].map_comp, Iso.inv_hom_id_app, D[f].map_id]
    exact (Iso.inv_hom_id_app (directImageIterateFrobeniusIso hp n R hX) (D[f].obj G)).symm
  have hh := congrArg (fun t => t.app G) h
  simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, rightUnitor_hom_app,
    leftUnitor_hom_app] at hh
  have hid : eY.hom.app (I[f].obj G) ≫ 𝟙 (I[f].obj G) = eY.hom.app (I[f].obj G) :=
    Category.comp_id _
  have hid' : I[f].map (eX.hom.app G) ≫ 𝟙 (I[f].obj G) = I[f].map (eX.hom.app G) :=
    Category.comp_id _
  rw [hid, hid'] at hh
  change _ ≫ I[f].map (eX.hom.app G) = eY.hom.app (I[f].obj G)
  rw [← hh]
  simp only [inverseImageSquare, projectionInverseImageIso, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app_assoc]

end Langlands.Geometry.EtaleAbsoluteFrobenius
