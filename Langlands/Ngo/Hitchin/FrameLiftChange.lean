import Langlands.Ngo.Hitchin.FrameQuotientFunctor
import Langlands.CategoryTheory.Sites.PseudofunctorPointFiberTestChange

/-! # Frame lifts under a change of test scheme -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open Langlands.GroupScheme
open Langlands.CategoryTheory.PseudofunctorPointFiber
open Langlands.CategoryTheory.PseudofunctorSquareGluing (toLoc_comp map_hom_app_mapComp'_inv_app_assoc)
open Langlands.CategoryTheory.PseudofunctorPointFiberTestChange (basePointsEquiv_restrict)

namespace Langlands.Ngo.Hitchin.RigidifiedRepresentation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 500000

section
variable {B : Scheme.{u}} (F : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u+1,u+1})
  {U R S T : Over B} (A : F.obj (.mk (op U))) (Q : F.obj (.mk (op T)))
  (f : S ⟶ T) {Z Z' : Over S} (w : Z.left ⟶ T) (hw : Z.hom ≫ f = w)

/-- Regard a lift over a pulled-back test object as a lift over the
original object, specifying the composite structure map. -/
def transferLift (c : Points F A ((F.map f.op.toLoc).toFunctor.obj Q) Z) :
    Points F A Q (Over.mk w) :=
  ⟨c.1, c.2 ≪≫ (Cat.Hom.toNatIso (F.mapComp' f.op.toLoc Z.hom.op.toLoc w.op.toLoc
    (toLoc_comp hw))).symm.app Q⟩

/-- The identifying isomorphisms acquire the same final factor. -/
theorem transferLift_composite (c d : Points F A ((F.map f.op.toLoc).toFunctor.obj Q) Z) :
    (transferLift F A Q f w hw c).2.hom ≫ (transferLift F A Q f w hw d).2.inv =
      c.2.hom ≫ d.2.inv := by
  simp [transferLift]

theorem transferLift_restrict (v : Z' ⟶ Z) (w' : Z'.left ⟶ T) (hw' : Z'.hom ≫ f = w')
    (c : Points F A ((F.map f.op.toLoc).toFunctor.obj Q) Z) :
    transferLift F A Q f w' hw' (restrict F A _ v c) =
      restrict F A Q (Over.homMk v.left (by
        change v.left ≫ w = w'
        rw [← hw, ← hw', ← Category.assoc, v.w]))
        (transferLift F A Q f w hw c) := by
  subst w w'
  exact basePointsEquiv_restrict F A Q f v c

theorem transferLift_post {Q' : F.obj (.mk (op T))} (e : Q ≅ Q')
    (c : Points F A ((F.map f.op.toLoc).toFunctor.obj Q) Z) :
    transferLift F A Q' f w hw (postLift F A ((F.map f.op.toLoc).toFunctor.mapIso e) c) =
      postLift F A e (transferLift F A Q f w hw c) := by
  refine Sigma.ext rfl (heq_of_eq (Iso.ext ?_))
  let i := (Cat.Hom.toNatIso (F.mapComp' f.op.toLoc Z.hom.op.toLoc w.op.toLoc (toLoc_comp hw))).inv
  exact (Category.assoc _ _ _).trans ((congrArg (c.2.hom ≫ ·) (i.naturality e.hom)).trans
    (Category.assoc _ _ _).symm)

theorem transferLift_id {Y : Over T}
    (c : Points F A ((F.map (𝟙 T).op.toLoc).toFunctor.obj Q) Y) :
    transferLift F A Q (𝟙 T) Y.hom (Category.comp_id _) c =
      postLift F A ((Cat.Hom.toNatIso (F.mapId (.mk (op T)))).app Q) c := by
  refine Sigma.ext rfl (heq_of_eq (Iso.ext ?_))
  change c.2.hom ≫ (F.mapComp' (𝟙 (.mk (op T))) Y.hom.op.toLoc Y.hom.op.toLoc).inv.toNatTrans.app Q = _
  rw [Pseudofunctor.mapComp'_id_comp_inv_app]
  rfl

theorem transferLift_comp (g : R ⟶ S) {Y : Over R} (v : Y.left ⟶ S) (hv : Y.hom ≫ g = v)
    (d : Y.left ⟶ T) (hd : Y.hom ≫ g ≫ f = d)
    (c : Points F A ((F.map (g ≫ f).op.toLoc).toFunctor.obj Q) Y) :
    transferLift F A Q (g ≫ f) d hd c =
      transferLift F A Q f d (by change v ≫ f = d; rw [← hv, Category.assoc, hd])
        (transferLift F A ((F.map f.op.toLoc).toFunctor.obj Q) g v hv
          (postLift F A ((Cat.Hom.toNatIso (F.mapComp f.op.toLoc g.op.toLoc)).app Q) c)) := by
  rw [show F.mapComp f.op.toLoc g.op.toLoc =
    F.mapComp' f.op.toLoc g.op.toLoc (g ≫ f).op.toLoc rfl from
      (F.mapComp'_eq_mapComp f.op.toLoc g.op.toLoc).symm]
  refine Sigma.ext rfl (heq_of_eq (Iso.ext ?_))
  simp only [transferLift, postLift, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Over.mk_hom,
    Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv, Functor.mapIso_hom, Category.assoc]
  rw [map_hom_app_mapComp'_inv_app_assoc f g Y.hom (g ≫ f) v d rfl hv hd Q]
  simp [← Cat.Hom₂.comp_app]

variable {N : Over B}
  (φ : ∀ {V : Over B} (a b : V ⟶ U),
      ((F.map a.op.toLoc).toFunctor.obj A ⟶ (F.map b.op.toLoc).toFunctor.obj A) → (V ⟶ N))

private def changeLabel {Y : Over T} {R : F.obj (.mk (op T))} (c d : Points F A R Y) :
    Y.left ⟶ N := φ c.1 d.1 (c.2.hom ≫ d.2.inv)

private theorem transferLift_label (c d : Points F A ((F.map f.op.toLoc).toFunctor.obj Q) Z) :
    changeLabel F A φ (transferLift F A Q f w hw c)
      (transferLift F A Q f w hw d) = changeLabel F A φ c d :=
  congrArg (φ c.1 d.1) (transferLift_composite F A Q f w hw c d)

def frameCompIso (g : R ⟶ S) :
    (F.map (g ≫ f).op.toLoc).toFunctor.obj Q ≅
      (F.map g.op.toLoc).toFunctor.obj ((F.map f.op.toLoc).toFunctor.obj Q) :=
  (Cat.Hom.toNatIso (F.mapComp f.op.toLoc g.op.toLoc)).app Q

private theorem transferLift_compIso (g : R ⟶ S) {Y : Over R} (v : Y.left ⟶ S)
    (hv : Y.hom ≫ g = v) (d : Y.left ⟶ T) (hd : Y.hom ≫ g ≫ f = d)
    (c : Points F A ((F.map (g ≫ f).op.toLoc).toFunctor.obj Q) Y) :
    transferLift F A Q (g ≫ f) d hd c =
      transferLift F A Q f d (by change v ≫ f = d; rw [← hv, Category.assoc, hd])
        (transferLift F A ((F.map f.op.toLoc).toFunctor.obj Q) g v hv
          (postLift F A (frameCompIso F Q f g) c)) :=
  transferLift_comp F A Q f g v hv d hd c

end

variable {k Ω : Type u} [Field k] [Field Ω] {X : Over (Spec (.of k))} {C : Over X.left}
  {J : CommGroupScheme C.left} {t : Spec (.of Ω) ⟶ Spec (.of k)}
  {p : Parameter X C (Over.mk t)} {x : Over.mk t ⟶ X}
  (E : RigidifiedRepresentation X J p x)
  {S T : Over (Spec (.of Ω))} (f : S ⟶ T)
  (Q : (markedParameterTests X J p x).Under T) {Z : Over S}
  (w : Z.left ⟶ T) (hw : Z.hom ≫ f = w)

local notation "D" => markedParameterTests X J p x

private def changeScalar {V : Over (Spec (.of Ω))} (a b : V ⟶ E.group.X) :
    ((D).pull a ((D).forget E.universal) ⟶ (D).pull b ((D).forget E.universal)) →
      (V ⟶ (markedGroup X J p x).X) := E.chartLabel (a := a) (b := b)

private theorem changeLabel_eq {Y : Over T} (c d : E.FrameLift Q Y) :
    changeLabel (D).F ((D).forget E.universal) E.changeScalar c d = E.frameDifference Q c d := rfl

/-- View a frame on a test of the pulled-back family as a frame of the
original family over the composite map. -/
def transferFrame (c : E.FrameLift ((D).pull f Q) Z) : E.FrameLift Q (Over.mk w) :=
  transferLift (D).F ((D).forget E.universal) Q f w hw c

theorem transferFrame_difference (c d : E.FrameLift ((D).pull f Q) Z) :
    E.frameDifference Q (E.transferFrame f Q w hw c) (E.transferFrame f Q w hw d) =
      E.frameDifference ((D).pull f Q) c d := by
  rw [← changeLabel_eq, ← changeLabel_eq]
  exact transferLift_label (D).F ((D).forget E.universal) Q f w hw E.changeScalar c d

theorem transferFrame_map {Q' : (D).Under T} (a : Q ⟶ Q') (c : E.FrameLift ((D).pull f Q) Z) :
    E.transferFrame f Q' w hw (E.mapLift (((D).F.map f.op.toLoc).toFunctor.map a) c) =
      E.mapLift a (E.transferFrame f Q w hw c) := by
  unfold mapLift transferFrame
  rw [show picardIso (((D).F.map f.op.toLoc).toFunctor.map a) =
    ((D).F.map f.op.toLoc).toFunctor.mapIso (picardIso a) from Iso.ext rfl]
  exact transferLift_post _ _ _ _ _ _ _ _

theorem transferFrame_id {Y : Over T} (c : E.FrameLift ((D).pull (𝟙 T) Q) Y) :
    E.transferFrame (𝟙 T) Q Y.hom (Category.comp_id _) c =
      E.mapLift (((D).F.mapId (.mk (op T))).hom.toNatTrans.app Q) c := by
  unfold mapLift transferFrame
  rw [show picardIso (((D).F.mapId (.mk (op T))).hom.toNatTrans.app Q) =
    (Cat.Hom.toNatIso ((D).F.mapId (.mk (op T)))).app Q from Iso.ext rfl]
  exact transferLift_id _ _ _ _

theorem transferFrame_comp {R : Over (Spec (.of Ω))} (g : R ⟶ S) {Y : Over R}
    (v : Y.left ⟶ S) (hv : Y.hom ≫ g = v) (d : Y.left ⟶ T) (hd : Y.hom ≫ g ≫ f = d)
    (c : E.FrameLift ((D).pull (g ≫ f) Q) Y) :
    E.transferFrame (g ≫ f) Q d hd c =
      E.transferFrame f Q d (by change v ≫ f = d; rw [← hv, Category.assoc, hd])
        (E.transferFrame g ((D).pull f Q) v hv
          (E.mapLift (frameCompIso (D).F Q f g).hom c)) := by
  unfold mapLift transferFrame
  rw [show picardIso (frameCompIso (D).F Q f g).hom = frameCompIso (D).F Q f g from Iso.ext rfl]
  exact transferLift_compIso (D).F ((D).forget E.universal) Q f g v hv d hd c

end Langlands.Ngo.Hitchin.RigidifiedRepresentation
