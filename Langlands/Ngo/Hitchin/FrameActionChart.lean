import Langlands.Ngo.Hitchin.FrameLabelPullback
import Mathlib.CategoryTheory.Action

/-! # The action groupoid of the framed Picard atlas -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor.ArrowDescent

namespace Langlands.Ngo.Hitchin.RigidifiedRepresentation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

variable {k Ω : Type u} [Field k] [Field Ω] {X : Over (Spec (.of k))} {C : Over X.left}
  {J : CommGroupScheme C.left} {t : Spec (.of Ω) ⟶ Spec (.of k)}
  {p : Parameter X C (Over.mk t)} {x : Over.mk t ⟶ X}
  (E : RigidifiedRepresentation X J p x) {T U : Over (Spec (.of Ω))}

local notation "D" => markedParameterTests X J p x
local notation "M" => markedGroup X J p x

/-- The universal framed torsor restricted to an atlas point. -/
abbrev frameAt (a : T ⟶ E.group.X) := (D).restrict a E.universal

@[simp] theorem point_frameAt (a : T ⟶ E.group.X) : E.point (E.frameAt a) = a := by
  exact (E.point_natural a E.universal).trans (by rw [point_universal, Category.comp_id])

/-- The underlying point in the unframed stack. -/
abbrev chartObj (a : T ⟶ E.group.X) : (D).Under T := (D).forget (E.frameAt a)

/-- The scalar of an arrow of the atlas. -/
abbrev chartLabel {a b : T ⟶ E.group.X} (e : E.chartObj a ⟶ E.chartObj b) : T ⟶ (M).X :=
  label (E.frameAt a) (E.frameAt b) e

theorem chartLabel_pullHom (a b : T ⟶ E.group.X) (e : E.chartObj a ⟶ E.chartObj b)
    (g : U ⟶ T) (r s : U ⟶ E.group.X) (h : g ≫ a = r) (l : g ≫ b = s) :
    E.chartLabel (a := r) (b := s)
      (@pullHom _ _ (D).F _ _ ((D).forget E.universal) ((D).forget E.universal)
        T a b e U g r s h l) = g ≫ E.chartLabel (a := a) (b := b) e :=
  label_pullHom E.universal E.universal a b e g r s h l

variable [Smooth J.X.hom]

/-- The action groupoid of points of the framed group on a test. -/
abbrev FrameAction (T : Over (Spec (.of Ω))) :=
  letI := E.framingAction
  ActionCategory (T ⟶ (M).X) (T ⟶ E.group.X)

/-- The action relation, with its scalar retained, is the arrow set of
this atlas over every test. -/
def chartArrows (a b : T ⟶ E.group.X) :
    letI := E.framingAction
    (E.chartObj a ⟶ E.chartObj b) ≃ {g : T ⟶ (M).X // g • a = b} := by
  letI := E.framingAction
  let e : (E.chartObj a ⟶ E.chartObj b) ≃
      ((E.frameAt a).torsor ⟶ (E.frameAt b).torsor) := Equiv.ulift
  refine (e.trans (E.frameArrows (E.frameAt a) (E.frameAt b))).trans
    (Equiv.subtypeEquivRight fun g => ?_)
  rw [point_frameAt, point_frameAt]

theorem chartLabel_injective (a b : T ⟶ E.group.X) :
    Function.Injective (E.chartLabel (a := a) (b := b)) :=
  fun _ _ h => (E.chartArrows a b).injective (Subtype.ext h)

abbrev actionPoint (a : E.FrameAction T) : T ⟶ E.group.X :=
  letI := E.framingAction
  a.back

/-- Send an action arrow to the unique underlying isomorphism with that label. -/
def chartMap (a b : E.FrameAction T) : (a ⟶ b) ≃ (E.chartObj (E.actionPoint a) ⟶ E.chartObj (E.actionPoint b)) := by
  letI := E.framingAction
  refine Equiv.trans (β := {g : T ⟶ (M).X // g • (E.actionPoint a) = (E.actionPoint b)}) ?_
    (E.chartArrows (E.actionPoint a) (E.actionPoint b)).symm
  exact { toFun := fun f => ⟨f.hom, f.map_val⟩
          invFun := fun g => Functor.Elements.homMk g.val g.property
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }

theorem chartLabel_chartMap {a b : E.FrameAction T} (f : a ⟶ b) :
    E.chartLabel (a := (E.actionPoint a)) (b := (E.actionPoint b)) (E.chartMap a b f) = f.hom := by
  let := E.framingAction
  exact congrArg Subtype.val ((E.chartArrows (E.actionPoint a) (E.actionPoint b)).apply_symm_apply ⟨f.hom, f.map_val⟩)

/-- The framed atlas on objects and isomorphisms. -/
def fromFrameAction (T : Over (Spec (.of Ω))) : E.FrameAction T ⥤ (D).Under T where
  obj a := E.chartObj (E.actionPoint a)
  map {a b} := E.chartMap a b
  map_id a := by
    apply E.chartLabel_injective (E.actionPoint a) (E.actionPoint a)
    exact (E.chartLabel_chartMap (𝟙 a)).trans (label_id (E.frameAt (E.actionPoint a))).symm
  map_comp {a b c} f g := by
    apply E.chartLabel_injective (E.actionPoint a) (E.actionPoint c)
    refine (E.chartLabel_chartMap (f ≫ g)).trans ?_
    refine Eq.trans ?_ (label_comp (E.frameAt (E.actionPoint a)) (E.frameAt (E.actionPoint b)) (E.frameAt (E.actionPoint c))
      (E.chartMap a b f) (E.chartMap b c g)).symm
    exact congrArg₂ (· * ·) (E.chartLabel_chartMap g).symm (E.chartLabel_chartMap f).symm

def fromFrameActionFullyFaithful (T : Over (Spec (.of Ω))) :
    (E.fromFrameAction T).FullyFaithful where
  preimage {a b} := (E.chartMap a b).symm
  map_preimage {a b} := (E.chartMap a b).apply_symm_apply
  preimage_map {a b} := (E.chartMap a b).symm_apply_apply

/-- The atlas covers exactly the objects admitting a frame over the test itself. -/
theorem mem_essImage_fromFrameAction (Q : (D).Under T) :
    (E.fromFrameAction T).essImage Q ↔ Nonempty (Framing.testMark X x T ⟶ (tor Q).X) := by
  let := E.framingAction
  constructor
  · rintro ⟨a, ⟨i⟩⟩
    exact ⟨(E.frameAt (E.actionPoint a)).frame ≫ (lower i.hom).iso.hom⟩
  · rintro ⟨y⟩
    let R : rigidifiedFiber X J p x T := ⟨tor Q, y⟩
    let e := (E.universal_property R).some.default
    let i : E.chartObj (E.point R) ≅ Q :=
      { hom := (D).lift e
        inv := (D).lift (Groupoid.inv e)
        hom_inv_id := congrArg (fun w => (D).lift w) (Groupoid.comp_inv e)
        inv_hom_id := congrArg (fun w => (D).lift w) (Groupoid.inv_comp e) }
    exact ⟨(E.point R : E.FrameAction T), ⟨i⟩⟩

end Langlands.Ngo.Hitchin.RigidifiedRepresentation
