import Langlands.AlgebraicGeometry.SimultaneousNormalizationInvariants
import Langlands.AlgebraicGeometry.Picard.StructureKernelFlatBaseChange
import Langlands.AlgebraicGeometry.Modules.HigherDirectImageBaseChange

/-! # Direct images with affine support and base change of normalization quotients -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.Scheme.Modules
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

namespace Langlands.AlgebraicGeometry.NormalizationQuotient
open Modules.DerivedSections

variable {S T Y Z : Scheme.{u}}

lemma quotient_comparison (y : Y ⟶ S) (ξ : Z ⟶ Y) [IsFinite ξ] (t : T ⟶ S) :
    ∃ e : (Scheme.Modules.pullback (pullback.fst y t)).obj (normalizationQuotient ξ) ≅
              normalizationQuotient (normalizationBaseChange y ξ t),
      (Scheme.Modules.pullback (pullback.fst y t)).map (normalizationQuotientπ ξ) ≫ e.hom =
        structurePushforwardBaseChange y ξ t ≫
          normalizationQuotientπ (normalizationBaseChange y ξ t) := by
  let p := pullback.fst (ξ ≫ y) t
  let b := pullback.fst y t
  let i := normalizationBaseChange y ξ t
  have h : IsPullback p i ξ b := by
    apply IsPullback.of_bot _ (fst_comp_eq_normalizationBaseChange_comp_fst y ξ t)
      (IsPullback.of_hasPullback y t)
    rw [show i ≫ pullback.snd y t = pullback.snd (ξ ≫ y) t by simp [i, normalizationBaseChange]]
    exact .of_hasPullback _ _
  let E := Picard.StructureKernelFlatBaseChange.structurePushforwardBaseChangeIso b ξ i p h
  have hE : E.hom = structurePushforwardBaseChange y ξ t := by
    change pushforwardBaseChange b ξ i p h.w (SheafOfModules.unit Z.ringCatSheaf) ≫
      (Scheme.Modules.pushforward i).map (pullbackUnitIso p).hom = _
    have hh := pullbackUnitAdjunction _ _ p
    rw [Adjunction.homEquiv_unit] at hh
    rw [pushforwardBaseChange_comp_pushforward_map, hh]
    rfl
  let F := Scheme.Modules.pullback b
  have hw : F.map (structureToPushforward ξ) ≫ E.hom =
      (pullbackUnitIso b).hom ≫ structureToPushforward i :=
    Picard.StructureKernelFlatBaseChange.structureMap_baseChange b ξ i p h.w
  refine ⟨PreservesCokernel.iso F (structureToPushforward ξ) ≪≫
    cokernel.mapIso _ (structureToPushforward i) (pullbackUnitIso b) E hw, ?_⟩
  rw [← hE]
  change F.map (cokernel.π (structureToPushforward ξ)) ≫ _ = _
  simp only [normalizationQuotientπ, Iso.trans_hom, ← Category.assoc,
    PreservesCokernel.π_iso_hom, cokernel.mapIso_hom, cokernel.map, cokernel.π_desc]
  rfl

section Vertical
variable {X X' Y' : Scheme.{u}} (b : T ⟶ S) (f : Y ⟶ S) (f' : Y' ⟶ T) (p : Y' ⟶ Y)
  (i : X ⟶ Y) (i' : X' ⟶ Y') (q : X' ⟶ X)
  (w : p ≫ f = f' ≫ b) (v : q ≫ i = i' ≫ p) (u' : q ≫ i ≫ f = (i' ≫ f') ≫ b)

include w v u' in
private lemma pushforwardSquare_vert (N : X'.Modules) :
    (Scheme.Modules.pushforwardComp i f).hom.app ((Scheme.Modules.pushforward q).obj N) ≫
      (pushforwardSquareIso b (i ≫ f) (i' ≫ f') q u').hom.app N =
    (Scheme.Modules.pushforward f).map ((pushforwardSquareIso p i i' q v).hom.app N) ≫
      (pushforwardSquareIso b f f' p w).hom.app ((Scheme.Modules.pushforward i').obj N) ≫
      (Scheme.Modules.pushforward b).map ((Scheme.Modules.pushforwardComp i' f').hom.app N) := by
  apply Scheme.Modules.hom_ext
  intro U
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
    pushforwardSquareIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Scheme.Modules.pushforwardComp_hom_app_app, Scheme.Modules.pushforwardComp_inv_app_app,
    Scheme.Modules.pushforwardCongr_hom_app_app, Category.assoc,
    Category.id_comp, Category.comp_id]
  change N.presheaf.map _ = N.presheaf.map _ ≫ N.presheaf.map _
  rw [← Functor.map_comp]
  congr 1

include w v u' in
private lemma pushforwardBaseChange_vert (N : X.Modules) :
    (Scheme.Modules.pullback b).map ((Scheme.Modules.pushforwardComp i f).hom.app N) ≫
      pushforwardBaseChange b (i ≫ f) (i' ≫ f') q u' N =
    pushforwardBaseChange b f f' p w ((Scheme.Modules.pushforward i).obj N) ≫
      (Scheme.Modules.pushforward f').map (pushforwardBaseChange p i i' q v N) ≫
      (Scheme.Modules.pushforwardComp i' f').hom.app ((Scheme.Modules.pullback q).obj N) := by
  rw [← Category.assoc, pushforwardBaseChange_comp_pushforward_map]
  apply ((Scheme.Modules.pullbackPushforwardAdjunction b).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, ← pushforwardBaseChangeOf_unit,
    pushforwardBaseChangeOf_homEquiv, Adjunction.homEquiv_naturality_right]
  simp only [Functor.comp_obj, pushforwardBaseChangeOf_homEquiv]
  have hu := pushforwardBaseChangeOf_homEquiv i p i' q v
    ((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app N)
  rw [pushforwardBaseChangeOf_unit, Adjunction.homEquiv_unit] at hu
  simp only [Functor.id_obj] at hu
  rw [hu, Functor.map_comp, Category.assoc, Category.assoc, ← NatTrans.naturality_assoc,
    pushforwardSquare_vert b f f' p i i' q w v u']
  rfl

lemma isIso_of_affine_support (h : IsPullback p f' f b) [IsAffineHom i]
    [IsAffineHom (i ≫ f)] (N : X.Modules) [N.IsQuasicoherent] (M : Y.Modules)
    (e : (Scheme.Modules.pushforward i).obj N ≅ M) :
    IsIso (pushforwardBaseChange b f f' p h.w M) := by
  let q := pullback.fst i p
  let j := pullback.snd i p
  have ht : IsPullback q j i p := .of_hasPullback i p
  have hu := ht.paste_vert h
  have := isIso_pushforwardBaseChange_of_isAffineHom p i j q ht N
  have := isIso_pushforwardBaseChange_of_isAffineHom b (i ≫ f) (j ≫ f') q hu N
  have : IsIso (pushforwardBaseChange b f f' p h.w ((Scheme.Modules.pushforward i).obj N)) := by
    have hv := pushforwardBaseChange_vert b f f' p i j q h.w ht.w hu.w N
    exact IsIso.of_isIso_fac_right hv.symm
  have hn := pushforwardBaseChange_naturality b f f' p h.w e.hom
  exact IsIso.of_isIso_fac_left hn

end Vertical
end Langlands.AlgebraicGeometry.NormalizationQuotient
