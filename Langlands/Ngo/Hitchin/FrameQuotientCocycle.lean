import Langlands.Ngo.Hitchin.FrameChartCocycle
import Langlands.Ngo.Hitchin.FrameQuotientObject
import Langlands.GroupScheme.TorsorInverse

/-! # The chart cocycle of a quotient torsor -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.CategoryTheory.PseudofunctorPointFiber (restrict Points)

namespace Langlands.Ngo.Hitchin.RigidifiedRepresentation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

section
variable {B : Scheme.{u}} (T : Over B) (G : GroupScheme B)
  (P : FppfTorsor ((baseChange T.hom).obj G)) {Y Y' : Over T}

/-- The difference of two sections of the quotient torsor, read in the
original marked group on a test over the base field. -/
def quotientScalar (v w : Y ⟶ T.iteratedSliceBackward.obj P.X) : Y.left ⟶ G.X :=
  (T.iteratedSliceEquiv.unitIso.app Y).hom.left ≫
    baseChangePointsEquiv T.hom G (T.iteratedSliceForward.obj Y)
      (P.difference (T.iteratedSliceForward.map v) (T.iteratedSliceForward.map w))

theorem quotientScalar_point {V : Over T.left} (v w : V ⟶ P.X) :
    quotientScalar T G P (T.iteratedSliceBackward.map v) (T.iteratedSliceBackward.map w) =
      baseChangePointsEquiv T.hom G V (P.difference v w) :=
  Category.id_comp _

theorem quotientScalar_self (v : Y ⟶ T.iteratedSliceBackward.obj P.X) :
    quotientScalar T G P v v = 1 := by
  unfold quotientScalar
  rw [P.difference_eq (one_smul _ _), map_one, MonObj.comp_one]

theorem quotientScalar_trans (v w r : Y ⟶ T.iteratedSliceBackward.obj P.X) :
    quotientScalar T G P v r = quotientScalar T G P w r * quotientScalar T G P v w := by
  have h {V : Over T.left} (a b c : V ⟶ P.X) :
      P.difference a c = P.difference b c * P.difference a b := by
    apply P.difference_eq
    rw [mul_smul, P.difference_smul, P.difference_smul]
  unfold quotientScalar
  rw [h _ (T.iteratedSliceForward.map w), map_mul, MonObj.comp_mul]

theorem quotientScalar_natural (v w : Y ⟶ T.iteratedSliceBackward.obj P.X) (g : Y' ⟶ Y) :
    quotientScalar T G P (g ≫ v) (g ≫ w) = g.left ≫ quotientScalar T G P v w := by
  have e : (T.iteratedSliceEquiv.unitIso.app Y').hom.left ≫
      (Over.map T.hom).map (T.iteratedSliceForward.map g) =
      g.left ≫ (T.iteratedSliceEquiv.unitIso.app Y).hom.left :=
    congrArg (fun z => Over.Hom.left z) (T.iteratedSliceEquiv.unitIso.hom.naturality g).symm
  unfold quotientScalar
  rw [Functor.map_comp, Functor.map_comp, ← P.comp_difference, baseChangePointsEquiv_naturality,
    ← Category.assoc, e, Category.assoc]

variable (U : Over B) [ModObj G.X U]
  (a : letI := TwistBaseChange.action T.hom G U
       P.EquivariantMap ((Over.pullback T.hom).obj U))

theorem quotientScalar_smul (v w : Y ⟶ T.iteratedSliceBackward.obj P.X) :
    letI := TwistBaseChange.action T.hom G U
    let b := TwistBaseChange.point T.hom U P.X a.hom
    quotientScalar T G P v w • (v.left ≫ b) = w.left ≫ b := by
  let := TwistBaseChange.action T.hom G U
  let V := T.iteratedSliceForward.obj Y
  let s : V ⟶ P.X := T.iteratedSliceForward.map v
  let t : V ⟶ P.X := T.iteratedSliceForward.map w
  let b := TwistBaseChange.point T.hom U P.X a.hom
  have h : baseChangePointsEquiv T.hom G V (P.difference s t) • ((Over.map T.hom).map s ≫ b) =
      (Over.map T.hom).map t ≫ b := by
    change TwistBaseChange.point T.hom G.X V (P.difference s t) • _ = _
    unfold b
    rw [← (Over.mapPullbackAdj T.hom).homEquiv_naturality_left_symm,
      ← (Over.mapPullbackAdj T.hom).homEquiv_naturality_left_symm,
      ← TwistBaseChange.point_smul T.hom G U, ← a.equivariant, P.difference_smul]
  let l := (T.iteratedSliceEquiv.unitIso.app Y).hom.left
  have e (f : Y ⟶ T.iteratedSliceBackward.obj P.X) :
      l ≫ (Over.map T.hom).map (T.iteratedSliceForward.map f) = f.left := by
    ext
    simp [l]
  have H := congrArg (l ≫ ·) h
  unfold s t at H
  rw [ModObj.comp_smul, ← Category.assoc l _ b, ← Category.assoc l _ b, e, e] at H
  exact H
end

section
variable {B S : Scheme.{u}} (L : MarkedTests B S) {U T N : Over B} (A : L.Framed U)
  (φ : ∀ {V : Over B} (a b : V ⟶ U),
    (L.forget (L.restrict a A) ⟶ L.forget (L.restrict b A)) → (V ⟶ N))
  {Z : Over T}

private def transitionLabel {Q : L.Under T} (c d : Points L.F (L.forget A) Q Z) : Z.left ⟶ N :=
  φ c.1 d.1 (c.2.hom ≫ d.2.inv)

private theorem effective_marked [L.F.IsStack (Scheme.fppfTopology.over B)]
    [Flat Z.hom.left] [LocallyOfFinitePresentation Z.hom.left] [Surjective Z.hom.left]
    {b : Z.left ⟶ U} (K : FrameChartCocycle L.F (L.forget A) (Z := Z) b) :
    ∃ (Q : L.Under T) (c : Points L.F (L.forget A) Q Z), c.1 = b ∧
      ∀ {Y : Over T} (v w : Y ⟶ Z),
        transitionLabel L A φ (restrict L.F (L.forget A) Q v c)
          (restrict L.F (L.forget A) Q w c) =
            φ (v.left ≫ b) (w.left ≫ b) (K.arrow v w) := by
  obtain ⟨Q, e, h⟩ := K.effective
  refine ⟨Q, ⟨b, e⟩, rfl, ?_⟩
  intro Y v w
  exact congrArg (φ (v.left ≫ b) (w.left ≫ b)) (h v w)
end

variable {k Ω : Type u} [Field k] [Field Ω] {X : Over (Spec (.of k))} {C : Over X.left}
  {J : CommGroupScheme C.left} {t : Spec (.of Ω) ⟶ Spec (.of k)}
  {p : Parameter X C (Over.mk t)} {x : Over.mk t ⟶ X}
  (E : RigidifiedRepresentation X J p x) {T : Over (Spec (.of Ω))}

local notation "D" => markedParameterTests X J p x
local notation "M" => markedGroup X J p x

private def transitionScalar {V : Over (Spec (.of Ω))} (a b : V ⟶ E.group.X) :
    ((D).forget ((D).restrict a E.universal) ⟶ (D).forget ((D).restrict b E.universal)) →
      (V ⟶ (M).X) := E.chartLabel (a := a) (b := b)

private theorem transitionLabel_eq {Q : (D).Under T} {Z : Over T} (c d : E.FrameLift Q Z) :
    transitionLabel (D) E.universal E.transitionScalar c d = E.frameDifference Q c d := rfl

variable [Smooth J.X.hom]
  (P : FppfTorsor ((baseChange T.hom).obj (markedGroup X J p x).toGrp))
  (a : letI := E.framingAction
       letI := TwistBaseChange.action T.hom (markedGroup X J p x).toGrp E.group.X
       P.EquivariantMap ((Over.pullback T.hom).obj E.group.X))

local notation "Z" => T.iteratedSliceBackward.obj P.X

/-- The map from the total space of the quotient torsor to the framed chart. -/
abbrev quotientPoint : (Z).left ⟶ E.group.X :=
  letI := E.framingAction
  letI := TwistBaseChange.action T.hom (M).toGrp E.group.X
  TwistBaseChange.point T.hom E.group.X P.X a.hom

variable {Y : Over T}

def quotientArrow (v w : Y ⟶ Z) :
    E.chartObj (v.left ≫ E.quotientPoint P a) ⟶ E.chartObj (w.left ≫ E.quotientPoint P a) :=
  letI := E.framingAction
  (E.chartArrows _ _).symm
    ⟨quotientScalar T (M).toGrp P v w, quotientScalar_smul T (M).toGrp P E.group.X a v w⟩

theorem chartLabel_quotientArrow (v w : Y ⟶ Z) :
    E.chartLabel (a := v.left ≫ E.quotientPoint P a) (b := w.left ≫ E.quotientPoint P a)
      (E.quotientArrow P a v w) = quotientScalar T (M).toGrp P v w := by
  let := E.framingAction
  exact congrArg Subtype.val ((E.chartArrows (v.left ≫ E.quotientPoint P a)
    (w.left ≫ E.quotientPoint P a)).apply_symm_apply
      ⟨quotientScalar T (M).toGrp P v w, quotientScalar_smul T (M).toGrp P E.group.X a v w⟩)

/-- Equivariance supplies chart arrows on every overlap of the torsor cover. -/
def quotientCocycle :
    FrameChartCocycle (D).F ((D).forget E.universal) («Z» := Z) (E.quotientPoint P a) where
  arrow v w := E.quotientArrow P a v w
  self v := by
    let b := v.left ≫ E.quotientPoint P a
    apply E.chartLabel_injective b b
    exact (E.chartLabel_quotientArrow P a v v).trans
      ((quotientScalar_self T (M).toGrp P v).trans (label_id (E.frameAt b)).symm)
  trans v w r := by
    let b := E.quotientPoint P a
    apply E.chartLabel_injective (v.left ≫ b) (r.left ≫ b)
    refine (label_comp (E.frameAt (v.left ≫ b)) (E.frameAt (w.left ≫ b))
      (E.frameAt (r.left ≫ b)) (E.quotientArrow P a v w) (E.quotientArrow P a w r)).trans ?_
    exact (congrArg₂ (· * ·) (E.chartLabel_quotientArrow P a w r)
      (E.chartLabel_quotientArrow P a v w)).trans
        ((quotientScalar_trans T (M).toGrp P v w r).symm.trans
          (E.chartLabel_quotientArrow P a v r).symm)
  natural v w g v' w' hv hw := by
    subst v' w'
    let b := E.quotientPoint P a
    apply E.chartLabel_injective ((g ≫ v).left ≫ b) ((g ≫ w).left ≫ b)
    refine (E.chartLabel_pullHom (v.left ≫ b) (w.left ≫ b) (E.quotientArrow P a v w)
      g.left _ _ (by rw [Over.comp_left, Category.assoc])
        (by rw [Over.comp_left, Category.assoc])).trans ?_
    exact (congrArg (g.left ≫ ·) (E.chartLabel_quotientArrow P a v w)).trans
      ((quotientScalar_natural T (M).toGrp P v w g).symm.trans
        (E.chartLabel_quotientArrow P a (g ≫ v) (g ≫ w)).symm)

private theorem transitionScalar_arrow (v w : Y ⟶ Z) :
    E.transitionScalar (v.left ≫ E.quotientPoint P a) (w.left ≫ E.quotientPoint P a)
      ((E.quotientCocycle P a).arrow v w) = quotientScalar T (M).toGrp P v w :=
  E.chartLabel_quotientArrow P a v w

/-- The descended Picard object has a lift on the given torsor with the
prescribed map to the chart and the prescribed differences. -/
theorem exists_quotientLift [IsAffineHom J.X.hom] :
    ∃ (Q : (D).Under T) (c : E.FrameLift Q Z), c.1 = E.quotientPoint P a ∧
      ∀ {Y : Over T} (v w : Y ⟶ Z),
        E.frameDifference Q (restrict (D).F ((D).forget E.universal) Q v c)
          (restrict (D).F ((D).forget E.universal) Q w c) =
            quotientScalar T (M).toGrp P v w := by
  have : (D).F.IsStack (Scheme.fppfTopology.over (Over.mk t).left) := parameterStack_isStack X J p
  have : Flat (Z).hom.left := P.flat
  have : LocallyOfFinitePresentation (Z).hom.left := P.lfp
  have : Surjective (Z).hom.left := P.surjective
  obtain ⟨Q, c, hc, h⟩ := effective_marked (D) E.universal E.transitionScalar
    (E.quotientCocycle P a)
  refine ⟨Q, c, hc, ?_⟩
  intro Y v w
  rw [← transitionLabel_eq, h v w, E.transitionScalar_arrow]

end Langlands.Ngo.Hitchin.RigidifiedRepresentation
