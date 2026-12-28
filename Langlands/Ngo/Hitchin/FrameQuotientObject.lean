import Langlands.Ngo.Hitchin.FrameFiberDifference
import Langlands.GroupScheme.TorsorPresheafComparison
import Langlands.GroupScheme.TorsorQuotientRestriction

/-! # The quotient object of an unframed Picard torsor -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.GroupScheme.FppfTorsor.ArrowDescent
open Langlands.CategoryTheory.PseudofunctorPointFiber (restrict)
open Langlands.AlgebraicGeometry.Stacks (pointFiberPresheaf)

namespace Langlands.Ngo.Hitchin.RigidifiedRepresentation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

variable {k Ω : Type u} [Field k] [Field Ω] {X : Over (Spec (.of k))} {C : Over X.left}
  {J : CommGroupScheme C.left} {t : Spec (.of Ω) ⟶ Spec (.of k)}
  {p : Parameter X C (Over.mk t)} {x : Over.mk t ⟶ X}
  (E : RigidifiedRepresentation X J p x) {T : Over (Spec (.of Ω))}
  (Q : (markedParameterTests X J p x).Under T)

local notation "D" => markedParameterTests X J p x
local notation "M" => markedGroup X J p x

/-- The presheaf of lifts to the atlas on schemes over the test scheme. -/
abbrev framePresheaf := pointFiberPresheaf (D).F ((D).forget E.universal) Q

def frameRep : (E.framePresheaf Q).RepresentableBy ((D).frameSpace Q) :=
  (Functor.RepresentableBy.equivUliftYonedaIso _ _).symm
    ((D).frameSpaceIso E.universal Q E.universal_framed)

variable [Smooth J.X.hom]

section
variable {Z Z' : Over T}

/-- Translate a lift by specifying its difference from the given lift. -/
def translateLift (g : Z.left ⟶ (M).X) (c : E.FrameLift Q Z) : E.FrameLift Q Z :=
  (E.differenceEquiv Q c).symm g

theorem translateLift_iff (g : Z.left ⟶ (M).X) (c d : E.FrameLift Q Z) :
    E.translateLift Q g c = d ↔ g = E.frameDifference Q c d :=
  (E.differenceEquiv Q c).symm_apply_eq

@[simp] theorem frameDifference_translate (g : Z.left ⟶ (M).X) (c : E.FrameLift Q Z) :
    E.frameDifference Q c (E.translateLift Q g c) = g :=
  (E.differenceEquiv Q c).apply_symm_apply g

theorem translateLift_point (g : Z.left ⟶ (M).X) (c : E.FrameLift Q Z) :
    letI := E.framingAction
    (E.translateLift Q g c).1 = g • c.1 := by
  have he := E.frameDifference_smul Q c (E.translateLift Q g c)
  rw [frameDifference_translate] at he
  exact he.symm

theorem translateLift_mul (g h : Z.left ⟶ (M).X) (c : E.FrameLift Q Z) :
    E.translateLift Q (g * h) c = E.translateLift Q g (E.translateLift Q h c) := by
  rw [translateLift_iff, frameDifference_trans E Q c (E.translateLift Q h c),
    frameDifference_translate, frameDifference_translate]

theorem translateLift_natural (v : Z' ⟶ Z) (g : Z.left ⟶ (M).X) (c : E.FrameLift Q Z) :
    restrict (D).F ((D).forget E.universal) Q v (E.translateLift Q g c) =
      E.translateLift Q (v.left ≫ g) (restrict (D).F ((D).forget E.universal) Q v c) := by
  symm
  rw [translateLift_iff, frameDifference_natural, frameDifference_translate]

end

/-- The action of the marked group on the actual fibre of the atlas. -/
def liftAction : PresheafTorsor.Action ((baseChange T.hom).obj (M).toGrp)
    (E.framePresheaf Q) where
  act {Z} g c := E.translateLift Q (Z := T.iteratedSliceBackward.obj Z)
    (baseChangePointsEquiv T.hom (M).toGrp Z g) c
  one_act {Z} c := by
    rw [map_one, translateLift_iff, frameDifference_self]
  mul_act {Z} g h c := by
    rw [map_mul, translateLift_mul]
  naturality {Z Z'} v g c := by
    rw [baseChangePointsEquiv_naturality]
    exact E.translateLift_natural Q (T.iteratedSliceBackward.map v) _ c
  simplyTransitive {Z} c d := by
    let e := baseChangePointsEquiv T.hom (M).toGrp Z
    let z := E.frameDifference Q (Z := T.iteratedSliceBackward.obj Z) c d
    exact ⟨e.symm z, (E.translateLift_iff Q _ _ _).mpr (e.apply_symm_apply _),
      fun g hg => e.eq_symm_apply.mpr ((E.translateLift_iff Q _ _ _).mp hg)⟩

/-- First projection of the point fibre, expressed on the changed base. -/
def frameProjection {Z : Over T.left} (c : (E.framePresheaf Q).obj (op Z)) :
    Z ⟶ (Over.pullback T.hom).obj E.group.X :=
  (TwistBaseChange.point T.hom E.group.X Z).symm c.1

omit [Smooth J.X.hom] in
theorem frameProjection_natural {Z Z' : Over T.left} (v : Z' ⟶ Z)
    (c : (E.framePresheaf Q).obj (op Z)) :
    E.frameProjection Q ((E.framePresheaf Q).map v.op c) = v ≫ E.frameProjection Q c := by
  apply (TwistBaseChange.point T.hom E.group.X Z').injective
  refine (Equiv.apply_symm_apply _ _).trans ?_
  rw [(Over.mapPullbackAdj T.hom).homEquiv_naturality_left_symm, frameProjection,
    Equiv.apply_symm_apply]
  rfl

theorem frameProjection_act {Z : Over T.left} (g : Z ⟶ ((baseChange T.hom).obj (M).toGrp).X)
    (c : (E.framePresheaf Q).obj (op Z)) :
    letI := E.framingAction
    letI := TwistBaseChange.action T.hom (M).toGrp E.group.X
    E.frameProjection Q ((E.liftAction Q).act g c) = g • E.frameProjection Q c := by
  let := E.framingAction
  let := TwistBaseChange.action T.hom (M).toGrp E.group.X
  apply (TwistBaseChange.point T.hom E.group.X Z).injective
  rw [TwistBaseChange.point_smul T.hom (M).toGrp E.group.X, frameProjection,
    frameProjection, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact E.translateLift_point Q (Z := T.iteratedSliceBackward.obj Z)
    (baseChangePointsEquiv T.hom (M).toGrp Z g) c

/-- The fppf torsor of lifts of `Q` to the framed Picard group. -/
def frameTorsor : FppfTorsor ((baseChange T.hom).obj (M).toGrp) := by
  let A := (tor Q).pullback ((D).m T)
  have : Flat ((D).frameSpace Q).hom := A.flat
  have : LocallyOfFinitePresentation ((D).frameSpace Q).hom := A.lfp
  have : Surjective ((D).frameSpace Q).hom := A.surjective
  exact (E.liftAction Q).realize (E.frameRep Q)

theorem frameRep_smul {Z : Over T.left} (g : Z ⟶ ((baseChange T.hom).obj (M).toGrp).X)
    (z : Z ⟶ (E.frameTorsor Q).X) :
    (E.frameRep Q).homEquiv (g • z) = (E.liftAction Q).act g ((E.frameRep Q).homEquiv z) := by
  have : Flat ((D).frameSpace Q).hom := (E.frameTorsor Q).flat
  have : LocallyOfFinitePresentation ((D).frameSpace Q).hom := (E.frameTorsor Q).lfp
  have : Surjective ((D).frameSpace Q).hom := (E.frameTorsor Q).surjective
  exact (E.liftAction Q).realize_smul (E.frameRep Q) g z

/-- The map to the framed Picard group given by the universal lift. -/
def frameMap : (E.frameTorsor Q).X ⟶ (Over.pullback T.hom).obj E.group.X :=
  E.frameProjection Q ((E.frameRep Q).homEquiv (𝟙 _))

theorem comp_frameMap {Z : Over T.left} (z : Z ⟶ (E.frameTorsor Q).X) :
    z ≫ E.frameMap Q = E.frameProjection Q ((E.frameRep Q).homEquiv z) := by
  rw [frameMap, ← frameProjection_natural, ← (E.frameRep Q).homEquiv_comp, Category.comp_id]

/-- An unframed torsor gives an object of the quotient by change of frame,
including on tests where the torsor admits no global frame. -/
def frameQuotientObject :
    letI := E.framingAction
    QuotientObject.Fiber (M).toGrp E.group.X T := by
  let := E.framingAction
  let := TwistBaseChange.action T.hom (M).toGrp E.group.X
  refine ⟨E.frameTorsor Q, E.frameMap Q, ?_⟩
  intro Z g z
  rw [comp_frameMap, comp_frameMap, frameRep_smul]
  exact E.frameProjection_act Q g _

end Langlands.Ngo.Hitchin.RigidifiedRepresentation
