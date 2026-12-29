import Langlands.Ngo.Hitchin.FrameTotalSpace
import Langlands.Ngo.Hitchin.FrameQuotientCocycle
import Langlands.GroupScheme.TorsorTwistDescent

/-! # Equivariance of the comparison of frame torsors -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor

namespace Langlands.Ngo.Hitchin.RigidifiedRepresentation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 600000

section
variable {B : Scheme.{u}} (G : GroupScheme B) {S T : Over B} (f : S ⟶ T)
  (L : Fiber G S) (P : Fiber G T)
  (a : (Over.map f).obj (S.iteratedSliceBackward.obj L.X) ⟶ T.iteratedSliceBackward.obj P.X)

/-- Factor the map of total spaces over `f` through the pullback. -/
def pullFrameArrow : L.X ⟶ ((reindex G f).obj P).X :=
  (P.pullbackPointsEquiv f.left L.X).symm (T.iteratedSliceForward.map a)

theorem pullFrameArrow_projection :
    (pullFrameArrow G f L P a).left ≫ FppfTorsor.projection G f P = a.left.left :=
  congrArg (fun z => z.left) ((P.pullbackPointsEquiv f.left L.X).apply_symm_apply
    (T.iteratedSliceForward.map a))

variable {V : Over S.left}

private theorem pullFrameArrow_point (v : V ⟶ L.X) :
    P.pullbackPointsEquiv f.left V (v ≫ pullFrameArrow G f L P a) =
      T.iteratedSliceForward.map ((Over.map f).map (S.iteratedSliceBackward.map v) ≫ a) := by
  rw [P.pullbackPointsEquiv_naturality, pullFrameArrow, Equiv.apply_symm_apply]
  rfl

private theorem scalar_reindex (g : V ⟶ ((baseChange S.hom).obj G).X) :
    (baseChangePointsEquiv T.hom G ((Over.map f.left).obj V)
      (baseChangePointsEquiv f.left ((baseChange T.hom).obj G) V
        (g ≫ (groupComparison G f).inv.hom.hom))).left =
      (baseChangePointsEquiv S.hom G V g).left := by
  change ((g.left ≫ (groupComparison G f).inv.hom.hom.left) ≫
    Limits.pullback.fst ((baseChange T.hom).obj G).X.hom f.left) ≫
      Limits.pullback.fst G.X.hom T.hom = g.left ≫ Limits.pullback.fst G.X.hom S.hom
  rw [Category.assoc, Category.assoc, groupComparison, Descent.pullbackComparison_inv_fst]

/-- It suffices to test the difference of the images of a point and its translate. -/
theorem pullFrameArrow_smul (g : V ⟶ ((baseChange S.hom).obj G).X) (v : V ⟶ L.X)
    (h : quotientScalar T G P ((Over.map f).map (S.iteratedSliceBackward.map v) ≫ a)
      ((Over.map f).map (S.iteratedSliceBackward.map (g • v)) ≫ a) =
        baseChangePointsEquiv S.hom G V g) :
    (g • v) ≫ pullFrameArrow G f L P a = g • (v ≫ pullFrameArrow G f L P a) := by
  let z := pullFrameArrow G f L P a
  let e := P.pullbackPointsEquiv f.left V
  let g' := g ≫ (groupComparison G f).inv.hom.hom
  have hd : P.difference (e (v ≫ z)) (e ((g • v) ≫ z)) =
      baseChangePointsEquiv f.left ((baseChange T.hom).obj G) V g' := by
    apply (baseChangePointsEquiv T.hom G ((Over.map f.left).obj V)).injective
    apply Over.OverMorphism.ext
    unfold e z
    rw [pullFrameArrow_point, pullFrameArrow_point]
    have hl := congrArg (fun i => i.left) h
    unfold quotientScalar at hl
    rw [Over.comp_left] at hl
    exact (Category.id_comp _).symm.trans (hl.trans (scalar_reindex G f g).symm)
  apply e.injective
  rw [show g • (v ≫ z) = _ from (P.pullback f.left).changeGroup_smul (groupComparison G f) g (v ≫ z)]
  refine Eq.trans ?_ (P.pullbackPointsEquiv_smul f.left V g' (v ≫ z)).symm
  rw [← hd, P.difference_smul]

end

variable {k Ω : Type u} [Field k] [Field Ω] {X : Over (Spec (.of k))} {C : Over X.left}
  {J : CommGroupScheme C.left} {t : Spec (.of Ω) ⟶ Spec (.of k)}
  {p : Parameter X C (Over.mk t)} {x : Over.mk t ⟶ X}
  (E : RigidifiedRepresentation X J p x) [Smooth J.X.hom]
  {S T : Over (Spec (.of Ω))} (Q : (markedParameterTests X J p x).Under T)

local notation "D" => markedParameterTests X J p x
local notation "M" => markedGroup X J p x

private theorem scalar_total_point {V : Over T.left} (v w : V ⟶ (E.frameTorsor Q).X) :
    quotientScalar T (M).toGrp (E.frameTorsor Q)
      (T.iteratedSliceBackward.map v) (T.iteratedSliceBackward.map w) =
    E.frameDifference Q (Z := T.iteratedSliceBackward.obj V)
      ((E.frameRep Q).homEquiv v) ((E.frameRep Q).homEquiv w) := by
  obtain ⟨g, rfl, -⟩ := (E.frameTorsor Q).simplyTransitive v w
  rw [E.frameDifference_smul_point, quotientScalar_point,
    (E.frameTorsor Q).difference_eq (show g • v = g • v from rfl)]

theorem scalar_total {Y : Over T} (v w : Y ⟶ E.frameTotal Q) :
    quotientScalar T (M).toGrp (E.frameTorsor Q) v w =
      E.frameDifference Q (E.totalFrameEquiv Q _ v) (E.totalFrameEquiv Q _ w) := by
  obtain ⟨W, y, rfl⟩ := Over.mk_surjective Y
  obtain ⟨V, a, rfl⟩ := Over.mk_surjective W
  obtain ⟨b, hb, rfl⟩ := Over.homMk_surjective y
  change V ⟶ T.left at b
  change b ≫ T.hom = a at hb
  subst a
  let r := T.iteratedSliceForward.map v
  let s := T.iteratedSliceForward.map w
  exact (E.scalar_total_point Q r s).trans
    (congrArg₂ (E.frameDifference Q (Z := T.iteratedSliceBackward.obj (Over.mk b)))
      (E.totalFrameEquiv_point Q r).symm (E.totalFrameEquiv_point Q s).symm)

theorem scalar_frameTransfer (f : S ⟶ T) {Y : Over S}
    (v w : Y ⟶ E.frameTotal ((D).pull f Q)) :
    quotientScalar T (M).toGrp (E.frameTorsor Q)
      ((Over.map f).map v ≫ E.frameTransfer Q f) ((Over.map f).map w ≫ E.frameTransfer Q f) =
    quotientScalar S (M).toGrp (E.frameTorsor ((D).pull f Q)) v w := by
  rw [E.scalar_total, E.scalar_total]
  refine Eq.trans ?_ (E.transferFrame_difference f Q (Y.hom ≫ f) rfl
    (E.totalFrameEquiv ((D).pull f Q) _ v) (E.totalFrameEquiv ((D).pull f Q) _ w))
  exact congrArg₂ (E.frameDifference Q (Z := (Over.map f).obj Y))
    (E.frameTransfer_point Q f v _ rfl) (E.frameTransfer_point Q f w _ rfl)

/-- The total space map factors through the pullback as an equivariant map. -/
def frameTransferEquivariant (f : S ⟶ T) :
    (E.frameTorsor ((D).pull f Q)).EquivariantMap
      (((reindex (M).toGrp f).obj (E.frameTorsor Q)).X) where
  hom := pullFrameArrow (M).toGrp f _ _ (E.frameTransfer Q f)
  equivariant {V} g v := by
    apply pullFrameArrow_smul
    rw [E.scalar_frameTransfer, quotientScalar_point,
      (E.frameTorsor ((D).pull f Q)).difference_eq (show g • v = g • v from rfl)]

/-- The comparison is an isomorphism since both objects are torsors. -/
def frameTransferTorsor (f : S ⟶ T) :
    E.frameTorsor ((D).pull f Q) ⟶ (reindex (M).toGrp f).obj (E.frameTorsor Q) :=
  (E.frameTransferEquivariant Q f).toHom

theorem frameTransferTorsor_projection (f : S ⟶ T) :
    (E.frameTransferTorsor Q f).iso.hom.left ≫
      FppfTorsor.projection (M).toGrp f (E.frameTorsor Q) = (E.frameTransfer Q f).left.left :=
  pullFrameArrow_projection (M).toGrp f _ _ (E.frameTransfer Q f)

theorem totalLift_left :
    (E.totalLift Q).1.left = (E.frameMap Q).left ≫ Limits.pullback.fst E.group.X.hom T.hom := by
  have h := E.frameRep_point (Q := Q) (𝟙 (E.frameTorsor Q).X)
  rw [Category.id_comp] at h
  exact congrArg (fun i => i.left) h

theorem frameTransfer_frameMap (f : S ⟶ T) :
    (E.frameTransfer Q f).left.left ≫ (E.frameMap Q).left ≫
      Limits.pullback.fst E.group.X.hom T.hom =
        (E.frameMap ((D).pull f Q)).left ≫ Limits.pullback.fst E.group.X.hom S.hom := by
  rw [← E.totalLift_left, ← E.totalLift_left]
  exact congrArg (fun c => c.1.left) (E.frameTransfer_lift Q f)

/-- The comparison on torsors is an arrow over the framed group. -/
def frameTransferQuotient (f : S ⟶ T) :
    letI := E.framingAction
    E.frameQuotientObject ((D).pull f Q) ⟶
      QuotientObject.restrict (M).toGrp E.group.X f (E.frameQuotientObject Q) := by
  let := E.framingAction
  let := TwistBaseChange.action S.hom (M).toGrp E.group.X
  let := TwistBaseChange.action T.hom (M).toGrp E.group.X
  refine QuotientObject.homMk (M).toGrp E.group.X (E.frameTransferTorsor Q f) ?_
  rw [QuotientObject.restrict_fst, ← Category.assoc]
  exact (congrArg (· ≫ (E.frameMap Q).left ≫ Limits.pullback.fst E.group.X.hom T.hom)
    (E.frameTransferTorsor_projection Q f)).trans (E.frameTransfer_frameMap Q f)

end Langlands.Ngo.Hitchin.RigidifiedRepresentation
