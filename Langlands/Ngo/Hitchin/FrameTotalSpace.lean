import Langlands.Ngo.Hitchin.FrameLiftChange
import Langlands.Ngo.Hitchin.FrameQuotientFullyFaithful

/-! # The total space of frames over a varying test scheme -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite
open Langlands.GroupScheme
open Langlands.CategoryTheory.PseudofunctorPointFiber (restrict restrict_id restrict_comp)

namespace Langlands.Ngo.Hitchin.RigidifiedRepresentation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 500000

private theorem bijective_on_slice {B : Scheme.{u}} {T : Over B} (V : Over T.left)
    (A : Over T → Type (u+1)) (φ : ∀ Y, (Y ⟶ T.iteratedSliceBackward.obj V) → A Y)
    (h : ∀ W : Over T.left, Function.Bijective (fun z : W ⟶ V => φ _ (T.iteratedSliceBackward.map z)))
    (Y : Over T) : Function.Bijective (φ Y) := by
  obtain ⟨S, y, rfl⟩ := Over.mk_surjective Y
  obtain ⟨R, a, rfl⟩ := Over.mk_surjective S
  obtain ⟨b, hb, rfl⟩ := Over.homMk_surjective y
  change R ⟶ T.left at b
  change b ≫ T.hom = a at hb
  subst a
  constructor
  · intro v w e
    exact congrArg T.iteratedSliceBackward.map
      ((h (Over.mk b)).1 (a₁ := T.iteratedSliceForward.map v) (a₂ := T.iteratedSliceForward.map w) e)
  · intro c
    obtain ⟨z, hz⟩ := (h (Over.mk b)).2 c
    exact ⟨T.iteratedSliceBackward.map z, hz⟩

variable {k Ω : Type u} [Field k] [Field Ω] {X : Over (Spec (.of k))} {C : Over X.left}
  {J : CommGroupScheme C.left} {t : Spec (.of Ω) ⟶ Spec (.of k)}
  {p : Parameter X C (Over.mk t)} {x : Over.mk t ⟶ X}
  (E : RigidifiedRepresentation X J p x) [Smooth J.X.hom]
  {S T : Over (Spec (.of Ω))} (Q : (markedParameterTests X J p x).Under T)

local notation "D" => markedParameterTests X J p x

/-- The frame torsor as an object of the slice of the test category. -/
abbrev frameTotal : Over T := T.iteratedSliceBackward.obj (E.frameTorsor Q).X

/-- The lift defined by the identity of the torsor of frames. -/
def totalLift : E.FrameLift Q (E.frameTotal Q) :=
  (E.frameRep Q).homEquiv (𝟙 (E.frameTorsor Q).X)

/-- Evaluating the universal lift represents the lifts on the entire slice. -/
def totalFrameEquiv (Y : Over T) : (Y ⟶ E.frameTotal Q) ≃ E.FrameLift Q Y := by
  let φ := fun (W : Over T) (v : W ⟶ E.frameTotal Q) =>
    restrict (D).F ((D).forget E.universal) Q v (E.totalLift Q)
  refine Equiv.ofBijective (φ Y) (bijective_on_slice (E.frameTorsor Q).X (E.FrameLift Q) φ ?_ Y)
  intro V
  have h : (fun z : V ⟶ (E.frameTorsor Q).X => φ _ (T.iteratedSliceBackward.map z)) =
      (E.frameRep Q).homEquiv := by
    funext z
    unfold φ totalLift
    rw [E.restrict_frameRep, Category.comp_id]
  rw [h]
  exact (E.frameRep Q).homEquiv.bijective

theorem totalFrameEquiv_point {V : Over T.left} (z : V ⟶ (E.frameTorsor Q).X) :
    E.totalFrameEquiv Q _ (T.iteratedSliceBackward.map z) = (E.frameRep Q).homEquiv z := by
  change restrict (D).F ((D).forget E.universal) Q _ (E.totalLift Q) = _
  rw [totalLift, E.restrict_frameRep, Category.comp_id]

theorem totalFrameEquiv_id : E.totalFrameEquiv Q _ (𝟙 _) = E.totalLift Q :=
  restrict_id (D).F ((D).forget E.universal) Q _ _

theorem totalFrameEquiv_comp {Y Z : Over T} (v : Y ⟶ Z) (w : Z ⟶ E.frameTotal Q) :
    E.totalFrameEquiv Q Y (v ≫ w) =
      restrict (D).F ((D).forget E.universal) Q v (E.totalFrameEquiv Q Z w) :=
  restrict_comp (D).F ((D).forget E.universal) Q w v (E.totalLift Q)

/-- The map on total spaces corresponding to transfer of frames along `f`. -/
def frameTransfer (f : S ⟶ T) :
    (Over.map f).obj (E.frameTotal ((D).pull f Q)) ⟶ E.frameTotal Q :=
  (E.totalFrameEquiv Q _).symm
    (E.transferFrame f Q _ rfl (E.totalLift ((D).pull f Q)))

theorem frameTransfer_lift (f : S ⟶ T) :
    E.totalFrameEquiv Q _ (E.frameTransfer Q f) =
      E.transferFrame f Q _ rfl (E.totalLift ((D).pull f Q)) :=
  (E.totalFrameEquiv Q _).apply_symm_apply _

theorem frameTransfer_point (f : S ⟶ T) {Y : Over S} (v : Y ⟶ E.frameTotal ((D).pull f Q))
    (w : Y.left ⟶ T) (hw : Y.hom ≫ f = w) :
    E.totalFrameEquiv Q (Over.mk w) (Over.homMk (v.left ≫ (E.frameTransfer Q f).left) (by
      change _ ≫ (E.frameTotal Q).hom = w
      rw [Category.assoc, Over.w, Over.map_obj_hom, ← Category.assoc, v.w, hw])) =
    E.transferFrame f Q w hw (E.totalFrameEquiv ((D).pull f Q) _ v) := by
  subst w
  change E.totalFrameEquiv Q _ ((Over.map f).map v ≫ E.frameTransfer Q f) = _
  rw [E.totalFrameEquiv_comp, E.frameTransfer_lift]
  exact (transferLift_restrict (D).F ((D).forget E.universal) Q f _ rfl v _ rfl
    (E.totalLift ((D).pull f Q))).symm

variable {Q} {Q' : (markedParameterTests X J p x).Under T}

abbrev totalMap (a : Q ⟶ Q') : E.frameTotal Q ⟶ E.frameTotal Q' :=
  T.iteratedSliceBackward.map (E.mapFrameSpace a)

theorem totalMap_lift (a : Q ⟶ Q') :
    E.totalFrameEquiv Q' _ (E.totalMap a) = E.mapLift a (E.totalLift Q) := by
  rw [totalMap, E.totalFrameEquiv_point, mapFrameSpace, Equiv.apply_symm_apply]
  rfl

theorem totalMap_point (a : Q ⟶ Q') {Y : Over T} (v : Y ⟶ E.frameTotal Q) :
    E.totalFrameEquiv Q' _ (v ≫ E.totalMap a) = E.mapLift a (E.totalFrameEquiv Q _ v) := by
  rw [E.totalFrameEquiv_comp, E.totalMap_lift]
  exact postLift_restrict (D).F ((D).forget E.universal) (picardIso a) v (E.totalLift Q)

theorem totalMap_left (a : Q ⟶ Q') : (E.totalMap a).left.left = (E.mapFrameSpace a).left := rfl

theorem totalFrame_ext {Y : Over T} {v w : Y ⟶ E.frameTotal Q}
    (h : E.totalFrameEquiv Q _ v = E.totalFrameEquiv Q _ w) : v.left.left = w.left.left :=
  congrArg (fun z => z.left.left) ((E.totalFrameEquiv Q Y).injective h)

set_option maxHeartbeats 1200000 in
theorem frameTransfer_natural (f : S ⟶ T) (a : Q ⟶ Q') :
    (E.mapFrameSpace (((D).F.map f.op.toLoc).toFunctor.map a)).left ≫
        (E.frameTransfer Q' f).left.left =
      (E.frameTransfer Q f).left.left ≫ (E.mapFrameSpace a).left := by
  let Z := E.frameTotal ((D).pull f Q)
  have h := E.frameTransfer_point Q' f
    (E.totalMap (((D).F.map f.op.toLoc).toFunctor.map a)) (Z.hom ≫ f) rfl
  rw [E.totalMap_lift, E.transferFrame_map] at h
  have h' := E.totalMap_point a (E.frameTransfer Q f)
  rw [E.frameTransfer_lift] at h'
  have e := E.totalFrame_ext (h.trans h'.symm)
  simp only [Over.homMk_left, Over.comp_left, E.totalMap_left] at e
  exact e

variable (Q)

theorem frameTransfer_id :
    (E.frameTransfer Q (𝟙 T)).left.left =
      (E.mapFrameSpace (((D).F.mapId (.mk (op T))).hom.toNatTrans.app Q)).left := by
  let Z := E.frameTotal ((D).pull (𝟙 T) Q)
  have h := E.frameTransfer_point Q (𝟙 T) (𝟙 Z) Z.hom (Category.comp_id _)
  rw [E.totalFrameEquiv_id, E.transferFrame_id] at h
  have e := E.totalFrame_ext (h.trans (E.totalMap_lift (Q := (D).pull (𝟙 T) Q)
    (Q' := Q) (((D).F.mapId (.mk (op T))).hom.toNatTrans.app Q)).symm)
  simp only [Over.homMk_left, Over.comp_left, Over.id_left, E.totalMap_left] at e
  exact e

set_option maxHeartbeats 1200000 in
theorem frameTransfer_comp {R : Over (Spec (.of Ω))} (f : S ⟶ T) (g : R ⟶ S) :
    (E.frameTransfer Q (g ≫ f)).left.left =
      (E.mapFrameSpace (frameCompIso (D).F Q f g).hom).left ≫
        (E.frameTransfer ((D).pull f Q) g).left.left ≫ (E.frameTransfer Q f).left.left := by
  let Y := E.frameTotal ((D).pull (g ≫ f) Q)
  let a := (frameCompIso (D).F Q f g).hom
  let v := Y.hom ≫ g
  let d := Y.hom ≫ g ≫ f
  let k : Over.mk v ⟶ E.frameTotal ((D).pull f Q) :=
    Over.homMk ((E.totalMap a).left ≫ (E.frameTransfer ((D).pull f Q) g).left) (by
      rw [Category.assoc, Over.w, Over.map_obj_hom, ← Category.assoc, Over.w]
      rfl)
  have hk : E.totalFrameEquiv ((D).pull f Q) _ k =
      E.transferFrame g ((D).pull f Q) v rfl (E.mapLift a (E.totalLift ((D).pull (g ≫ f) Q))) := by
    rw [← E.totalMap_lift]
    exact E.frameTransfer_point _ g (E.totalMap a) v rfl
  have h := E.frameTransfer_point Q f k d (Category.assoc _ _ _)
  rw [hk] at h
  have h' := (E.frameTransfer_lift Q (g ≫ f)).trans
    (E.transferFrame_comp f Q g v rfl d rfl (E.totalLift ((D).pull (g ≫ f) Q)))
  have e := E.totalFrame_ext (h'.trans h.symm)
  simp only [k, Over.homMk_left, Over.comp_left, E.totalMap_left, Category.assoc] at e
  exact e

end Langlands.Ngo.Hitchin.RigidifiedRepresentation
