import Langlands.Ngo.Hitchin.FrameQuotientFunctor
import Langlands.AlgebraicGeometry.AlgebraicSpace.FppfQuotientRepresentability

/-! # Recovering Picard arrows by descent on the frame cover -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.CategoryTheory.PseudofunctorPointFiber
open Langlands.CategoryTheory.PseudofunctorSquareGluing (pullHom_comp' pullIso_symm)
open Langlands.AlgebraicGeometry.AlgebraicSpace (generate_singleton_mem_fppfTopology)

namespace Langlands.Ngo.Hitchin.RigidifiedRepresentation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

section
variable {B : Scheme.{u}} (F : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u+1,u+1})
  {U T : Over B} (A : F.obj (.mk (op U))) {Q R : F.obj (.mk (op T))}
  {Z Y : Over T}

private theorem pull_pair (a : Z.left ⟶ U)
    (c : (F.map a.op.toLoc).toFunctor.obj A ≅ (F.map Z.hom.op.toLoc).toFunctor.obj Q)
    (d : (F.map a.op.toLoc).toFunctor.obj A ≅ (F.map Z.hom.op.toLoc).toFunctor.obj R)
    (v : Y ⟶ Z) :
    (F.presheafHom Q R).map v.op (c.inv ≫ d.hom) =
      (restrict F A Q v ⟨a, c⟩).2.inv ≫ (restrict F A R v ⟨a, d⟩).2.hom := by
  refine (pullHom_comp' (F := F) (M₁ := Q) (M₂ := A) (M₃ := R)
    (f₁ := Z.hom) (f₂ := a) (f₃ := Z.hom) c.inv d.hom v.left
    Y.hom (v.left ≫ a) Y.hom v.w rfl v.w).trans ?_
  have hi := congrArg Iso.hom (pullIso_symm (F := F) (M₁ := A) (M₂ := Q)
    (f₁ := a) (f₂ := Z.hom) c v.left (v.left ≫ a) Y.hom rfl v.w)
  exact congrArg (· ≫ (restrict F A R v ⟨a, d⟩).2.hom) hi.symm

private theorem pair_eq {C : Type (u+1)} [Category.{u+1} C] {P P' Q R : C}
    (c : P ≅ Q) (c' : P' ≅ Q) (d : P ≅ R) (d' : P' ≅ R)
    (h : c.hom ≫ c'.inv = d.hom ≫ d'.inv) : c.inv ≫ d.hom = c'.inv ≫ d'.hom := by
  rw [← cancel_epi c.hom, Iso.hom_inv_id_assoc, ← Category.assoc, h, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

private theorem unique_arrow [F.IsPrestack (Scheme.fppfTopology.over B)]
    [Flat Z.hom.left] [LocallyOfFinitePresentation Z.hom.left] [Surjective Z.hom.left]
    (e : (F.presheafHom Q R).obj (op Z))
    (he : ∀ {Y : Over T} (v w : Y ⟶ Z),
      (F.presheafHom Q R).map v.op e = (F.presheafHom Q R).map w.op e) :
    ∃! f : Q ⟶ R, (F.map Z.hom.op.toLoc).toFunctor.map f = e := by
  let p := fun _ : PUnit.{1} => Z.hom
  have hp : Sieve.ofArrows _ p ∈ (Scheme.fppfTopology.over B) T := by
    unfold p
    rw [Sieve.ofArrows, Presieve.ofArrows_pUnit]
    exact generate_singleton_mem_fppfTopology Z.hom
  let L := Pseudofunctor.DescentData.subtypeCompatibleHomEquiv F p (M := Q) (N := R)
    ⟨fun _ => e, fun _ _ _ v w _ => he v w⟩
  have h := F.fullyFaithfulToDescentData p hp
  obtain ⟨f, hf⟩ := h.map_surjective L
  refine ⟨f, congrArg (fun i => Pseudofunctor.DescentData.Hom.hom i PUnit.unit) hf, ?_⟩
  intro j hj
  apply h.map_injective
  rw [hf]
  exact Pseudofunctor.DescentData.hom_ext (fun _ => hj)

variable {N : Over B}
  (φ : ∀ {V : Over B} (a b : V ⟶ U),
    ((F.map a.op.toLoc).toFunctor.obj A ⟶ (F.map b.op.toLoc).toFunctor.obj A) → (V ⟶ N))

private def overlapLabel (c : Points F A Q Z) (v w : Y ⟶ Z) : Y.left ⟶ N :=
  φ (v.left ≫ c.1) (w.left ≫ c.1)
    ((restrict F A Q v c).2.hom ≫ (restrict F A Q w c).2.inv)

private theorem recover [F.IsPrestack (Scheme.fppfTopology.over B)]
    [Flat Z.hom.left] [LocallyOfFinitePresentation Z.hom.left] [Surjective Z.hom.left]
    (hi : ∀ {V : Over B} (a b : V ⟶ U), Function.Injective (φ a b))
    (isoOf : (Q ⟶ R) → (Q ≅ R)) (hiso : ∀ f, (isoOf f).hom = f)
    (c : Points F A Q Z) (d : Points F A R Z) (h : c.1 = d.1)
    (ha : ∀ {Y : Over T} (v w : Y ⟶ Z),
      overlapLabel F A φ c v w = overlapLabel F A φ d v w) :
    ∃! f : Q ⟶ R, postLift F A (isoOf f) c = d := by
  obtain ⟨a, c⟩ := c
  obtain ⟨b, d⟩ := d
  change a = b at h
  subst b
  have he : ∀ {Y : Over T} (v w : Y ⟶ Z),
      (F.presheafHom Q R).map v.op (c.inv ≫ d.hom) =
        (F.presheafHom Q R).map w.op (c.inv ≫ d.hom) := by
    intro Y v w
    rw [pull_pair F A a c d v, pull_pair F A a c d w]
    exact pair_eq _ _ _ _ (hi (v.left ≫ a) (w.left ≫ a) (ha v w))
  have iff (f : Q ⟶ R) : postLift F A (isoOf f) (Z := Z) ⟨a, c⟩ = ⟨a, d⟩ ↔
      (F.map Z.hom.op.toLoc).toFunctor.map f = c.inv ≫ d.hom := by
    change (Sigma.mk a (c ≪≫ (F.map Z.hom.op.toLoc).toFunctor.mapIso (isoOf f)) :
      Points F A R Z) = ⟨a, d⟩ ↔ _
    constructor
    · intro hh
      have heq := congrArg Iso.hom (eq_of_heq (Sigma.mk.inj hh).2)
      simp only [Iso.trans_hom, Functor.mapIso_hom, hiso] at heq
      rw [← heq, Iso.inv_hom_id_assoc]
    · intro hh
      refine Sigma.ext rfl (heq_of_eq (Iso.ext ?_))
      simp only [Iso.trans_hom, Functor.mapIso_hom, hiso, hh, Iso.hom_inv_id_assoc]
  simp_rw [iff]
  exact unique_arrow F (Z := Z) (Q := Q) (R := R) (c.inv ≫ d.hom) he

section
variable {S : Scheme.{u}} (L : MarkedTests B S) (P : L.Framed U)
  (label : ∀ {V : Over B} (a b : V ⟶ U),
    (L.forget (L.restrict a P) ⟶ L.forget (L.restrict b P)) → (V ⟶ N))
  {Q' R' : L.Under T}

private def liftScalar (c d : Points L.F (L.forget P) Q' Z) : Z.left ⟶ N :=
  label c.1 d.1 (c.2.hom ≫ d.2.inv)

private theorem recover_marked [L.F.IsPrestack (Scheme.fppfTopology.over B)]
    [Flat Z.hom.left] [LocallyOfFinitePresentation Z.hom.left] [Surjective Z.hom.left]
    (hi : ∀ {V : Over B} (a b : V ⟶ U), Function.Injective (label a b))
    (isoOf : (Q' ⟶ R') → (Q' ≅ R')) (hiso : ∀ f, (isoOf f).hom = f)
    (c : Points L.F (L.forget P) Q' Z) (d : Points L.F (L.forget P) R' Z) (h : c.1 = d.1)
    (ha : ∀ (Y : Over T) (v w : Y ⟶ Z),
      liftScalar L P label (restrict L.F (L.forget P) Q' v c) (restrict L.F (L.forget P) Q' w c) =
      liftScalar L P label (restrict L.F (L.forget P) R' v d) (restrict L.F (L.forget P) R' w d)) :
    ∃! f : Q' ⟶ R', postLift L.F (L.forget P) (isoOf f) c = d :=
  recover L.F (L.forget P) (Z := Z) (Q := Q') (R := R') (N := N)
    label hi isoOf hiso c d h (fun v w => ha _ v w)
end

private theorem slice_surjective (Y : Over T) : ∃ V, T.iteratedSliceBackward.obj V = Y := by
  obtain ⟨W, y, rfl⟩ := Over.mk_surjective Y
  obtain ⟨V, a, rfl⟩ := Over.mk_surjective W
  obtain ⟨b, hb, rfl⟩ := Over.homMk_surjective y
  change V ⟶ T.left at b
  change b ≫ T.hom = a at hb
  subst a
  exact ⟨Over.mk b, rfl⟩

private theorem slice_pair {X : Over T.left}
    (P : ∀ Y : Over T, (Y ⟶ T.iteratedSliceBackward.obj X) →
      (Y ⟶ T.iteratedSliceBackward.obj X) → Prop)
    (h : ∀ (V : Over T.left) (a b : V ⟶ X),
      P _ (T.iteratedSliceBackward.map a) (T.iteratedSliceBackward.map b)) :
    ∀ Y a b, P Y a b := by
  intro Y a b
  obtain ⟨V, rfl⟩ := slice_surjective Y
  exact h V (T.iteratedSliceForward.map a) (T.iteratedSliceForward.map b)

end

variable {k Ω : Type u} [Field k] [Field Ω] {X : Over (Spec (.of k))} {C : Over X.left}
  {J : CommGroupScheme C.left} {t : Spec (.of Ω) ⟶ Spec (.of k)}
  {p : Parameter X C (Over.mk t)} {x : Over.mk t ⟶ X}
  (E : RigidifiedRepresentation X J p x) {T : Over (Spec (.of Ω))}
  {Q R : (markedParameterTests X J p x).Under T}

local notation "D" => markedParameterTests X J p x
local notation "M" => markedGroup X J p x

variable [Smooth J.X.hom]

theorem frameDifference_smul_point {Z : Over T.left}
    (g : Z ⟶ ((baseChange T.hom).obj (M).toGrp).X) (z : Z ⟶ (E.frameTorsor Q).X) :
    E.frameDifference Q (Z := T.iteratedSliceBackward.obj Z)
      ((E.frameRep Q).homEquiv z) ((E.frameRep Q).homEquiv (g • z)) =
      baseChangePointsEquiv T.hom (M).toGrp Z g := by
  rw [frameRep_smul]
  exact E.frameDifference_translate Q (Z := T.iteratedSliceBackward.obj Z) _ _

theorem frameDifference_transport (i : E.frameTorsor Q ⟶ E.frameTorsor R)
    {Z : Over T.left} (v w : Z ⟶ (E.frameTorsor Q).X) :
    E.frameDifference Q (Z := T.iteratedSliceBackward.obj Z)
      ((E.frameRep Q).homEquiv v) ((E.frameRep Q).homEquiv w) =
    E.frameDifference R (Z := T.iteratedSliceBackward.obj Z)
      ((E.frameRep R).homEquiv (v ≫ i.iso.hom)) ((E.frameRep R).homEquiv (w ≫ i.iso.hom)) := by
  obtain ⟨g, rfl, -⟩ := (E.frameTorsor Q).simplyTransitive v w
  rw [i.equivariant, frameDifference_smul_point, frameDifference_smul_point]

theorem frameRep_point {Z : Over T.left} (z : Z ⟶ (E.frameTorsor Q).X) :
    ((E.frameRep Q).homEquiv z).1 =
      TwistBaseChange.point T.hom E.group.X Z (z ≫ E.frameMap Q) := by
  rw [comp_frameMap, frameProjection, Equiv.apply_symm_apply]

omit [Smooth J.X.hom] in
theorem restrict_frameRep {V W : Over T.left} (v : V ⟶ W) (z : W ⟶ (D).frameSpace Q) :
    restrict (D).F ((D).forget E.universal) Q (T.iteratedSliceBackward.map v)
      ((E.frameRep Q).homEquiv z) = (E.frameRep Q).homEquiv (v ≫ z) :=
  ((E.frameRep Q).homEquiv_comp v z).symm

private theorem transport_overlap (i : E.frameTorsor Q ⟶ E.frameTorsor R) :
    ∀ (Y : Over T) (v w : Y ⟶ T.iteratedSliceBackward.obj (E.frameTorsor Q).X),
    let Z := T.iteratedSliceBackward.obj (E.frameTorsor Q).X
    let c : E.FrameLift Q Z := (E.frameRep Q).homEquiv (𝟙 _)
    let d : E.FrameLift R Z := (E.frameRep R).homEquiv i.iso.hom
    E.frameDifference Q (restrict (D).F ((D).forget E.universal) Q v c)
      (restrict (D).F ((D).forget E.universal) Q w c) =
    E.frameDifference R (restrict (D).F ((D).forget E.universal) R v d)
      (restrict (D).F ((D).forget E.universal) R w d) := by
  refine slice_pair (T := T) (X := (E.frameTorsor Q).X) _ ?_
  intro V v w
  dsimp only
  rw [restrict_frameRep, restrict_frameRep, restrict_frameRep, restrict_frameRep,
    Category.comp_id, Category.comp_id]
  exact E.frameDifference_transport i v w

private def atlasScalar {Y : Over (Spec (.of Ω))} (a b : Y ⟶ E.group.X) :
    ((D).forget ((D).restrict a E.universal) ⟶ (D).forget ((D).restrict b E.universal)) →
      (Y ⟶ (M).X) := E.chartLabel (a := a) (b := b)

omit [Smooth J.X.hom] in
private theorem liftScalar_eq {Z : Over T} (c d : E.FrameLift Q Z) :
    liftScalar (D) E.universal E.atlasScalar c d = E.frameDifference Q c d := rfl

variable [IsAffineHom J.X.hom]

theorem existsUnique_mapLift {Z : Over T}
    [Flat Z.hom.left] [LocallyOfFinitePresentation Z.hom.left] [Surjective Z.hom.left]
    (c : E.FrameLift Q Z) (d : E.FrameLift R Z) (h : c.1 = d.1)
    (ha : ∀ (Y : Over T) (v w : Y ⟶ Z),
      E.frameDifference Q (restrict (D).F ((D).forget E.universal) Q v c)
        (restrict (D).F ((D).forget E.universal) Q w c) =
      E.frameDifference R (restrict (D).F ((D).forget E.universal) R v d)
        (restrict (D).F ((D).forget E.universal) R w d)) :
    ∃! f : Q ⟶ R, E.mapLift f c = d := by
  have : (D).F.IsStack (Scheme.fppfTopology.over (Over.mk t).left) := parameterStack_isStack X J p
  refine recover_marked (D) E.universal E.atlasScalar E.chartLabel_injective
    picardIso (fun _ => rfl) c d h ?_
  intro Y v w
  rw [liftScalar_eq, liftScalar_eq]
  exact ha Y v w

/-- A map of frame torsors respecting the map to the rigidified group
comes from a unique Picard arrow. -/
theorem existsUnique_mapFrameSpace (i : E.frameTorsor Q ⟶ E.frameTorsor R)
    (hi : i.iso.hom ≫ E.frameMap R = E.frameMap Q) :
    ∃! f : Q ⟶ R, E.mapFrameSpace f = i.iso.hom := by
  let Z := T.iteratedSliceBackward.obj (E.frameTorsor Q).X
  let c : E.FrameLift Q Z := (E.frameRep Q).homEquiv (𝟙 _)
  let d : E.FrameLift R Z := (E.frameRep R).homEquiv i.iso.hom
  have h : c.1 = d.1 := by
    unfold c d
    rw [frameRep_point, frameRep_point, Category.id_comp, hi]
  have : Flat Z.hom.left := (E.frameTorsor Q).flat
  have : LocallyOfFinitePresentation Z.hom.left := (E.frameTorsor Q).lfp
  have : Surjective Z.hom.left := (E.frameTorsor Q).surjective
  have H := E.existsUnique_mapLift c d h (E.transport_overlap i)
  have Hiff (f : Q ⟶ R) : E.mapFrameSpace f = i.iso.hom ↔ E.mapLift f c = d := by
    rw [← (E.frameRep R).homEquiv.injective.eq_iff, mapFrameSpace, Equiv.apply_symm_apply]
  simp_rw [Hiff]
  exact H

/-- Full faithfulness on the whole fibre over any test scheme. -/
def toFrameQuotientFullyFaithful (T : Over (Spec (.of Ω))) :
    (E.toFrameQuotient T).FullyFaithful := by
  let := E.framingAction
  let := TwistBaseChange.action T.hom (M).toGrp E.group.X
  have : (E.toFrameQuotient T).Faithful := by
    constructor
    intro Q R f j h
    have H := E.existsUnique_mapFrameSpace (E.mapFrameTorsor f) (E.mapFrameSpace_frameMap f)
    exact H.unique rfl (congrArg (fun i : (E.toFrameQuotient T).obj Q ⟶
      (E.toFrameQuotient T).obj R => i.e.iso.hom) h.symm)
  have : (E.toFrameQuotient T).Full := by
    constructor
    intro Q R i
    obtain ⟨f, hf, -⟩ := E.existsUnique_mapFrameSpace (Q := Q) (R := R) i.e i.comm
    exact ⟨f, QuotientObject.Hom.ext (FppfTorsor.Hom.ext (Iso.ext hf))⟩
  exact Functor.FullyFaithful.ofFullyFaithful _

end Langlands.Ngo.Hitchin.RigidifiedRepresentation
