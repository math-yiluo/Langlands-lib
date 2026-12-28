import Langlands.Ngo.Hitchin.FrameQuotientObject

/-! # Functoriality of the quotient object of a Picard torsor -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.CategoryTheory.PseudofunctorPointFiber
open Langlands.CategoryTheory.PseudofunctorSquareGluing (pullHom_comp')

namespace Langlands.Ngo.Hitchin.RigidifiedRepresentation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

section
variable {B : Scheme.{u}} (F : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u+1,u+1})
  {U T : Over B} (A : F.obj (.mk (op U))) {Q R S : F.obj (.mk (op T))}
  {Z Z' : Over T}

/-- Change the target of the identifying isomorphism of a lift. -/
def postLift (e : Q ≅ R) (c : Points F A Q Z) : Points F A R Z :=
  ⟨c.1, c.2 ≪≫ (F.map Z.hom.op.toLoc).toFunctor.mapIso e⟩

theorem postLift_restrict (e : Q ≅ R) (v : Z' ⟶ Z) (c : Points F A Q Z) :
    restrict F A R v (postLift F A e c) = postLift F A e (restrict F A Q v c) := by
  refine Sigma.ext rfl (heq_of_eq (Iso.ext ?_))
  refine (pullHom_comp' (F := F) (M₁ := A) (M₂ := Q) (M₃ := R)
    (f₁ := c.1) (f₂ := Z.hom) (f₃ := Z.hom) c.2.hom
    ((F.map Z.hom.op.toLoc).toFunctor.map e.hom) v.left
    (v.left ≫ c.1) Z'.hom Z'.hom rfl v.w v.w).trans ?_
  congr 1
  unfold pullHom
  rw [F.mapComp'_naturality_2]
  rfl

theorem postLift_refl (c : Points F A Q Z) : postLift F A (Iso.refl Q) c = c := by
  refine Sigma.ext rfl (heq_of_eq (Iso.ext ?_))
  simp [postLift]

theorem postLift_trans (e : Q ≅ R) (i : R ≅ S) (c : Points F A Q Z) :
    postLift F A (e ≪≫ i) c = postLift F A i (postLift F A e c) := by
  refine Sigma.ext rfl (heq_of_eq (Iso.ext ?_))
  simp [postLift]

theorem postLift_composite (e : Q ≅ R) (c d : Points F A Q Z) :
    (postLift F A e c).2.hom ≫ (postLift F A e d).2.inv = c.2.hom ≫ d.2.inv := by
  simp [postLift, ← Functor.map_comp_assoc]

end

variable {k Ω : Type u} [Field k] [Field Ω] {X : Over (Spec (.of k))} {C : Over X.left}
  {J : CommGroupScheme C.left} {t : Spec (.of Ω) ⟶ Spec (.of k)}
  {p : Parameter X C (Over.mk t)} {x : Over.mk t ⟶ X}
  (E : RigidifiedRepresentation X J p x) {T : Over (Spec (.of Ω))}
  {Q R S : (markedParameterTests X J p x).Under T}

local notation "D" => markedParameterTests X J p x
local notation "M" => markedGroup X J p x

/-- The isomorphism underlying a Picard arrow in the stack fibre. -/
def picardIso (f : Q ⟶ R) : Q ≅ R := by
  have hg : IsGroupoid ((D).Under T) := classifying_isGroupoid _ _
  have : IsIso f := @IsGroupoid.all_isIso _ _ hg _ _ f
  exact asIso f

/-- The map on lifts induced by a Picard arrow. -/
def mapLift (f : Q ⟶ R) {Z : Over T} (c : E.FrameLift Q Z) : E.FrameLift R Z :=
  postLift (D).F ((D).forget E.universal) (picardIso f) c

theorem mapLift_id {Z : Over T} (c : E.FrameLift Q Z) : E.mapLift (𝟙 Q) c = c := by
  unfold mapLift
  rw [show picardIso (𝟙 Q) = Iso.refl Q from Iso.ext rfl, postLift_refl]

theorem mapLift_comp (f : Q ⟶ R) (j : R ⟶ S) {Z : Over T} (c : E.FrameLift Q Z) :
    E.mapLift (f ≫ j) c = E.mapLift j (E.mapLift f c) := by
  unfold mapLift
  rw [show picardIso (f ≫ j) = picardIso f ≪≫ picardIso j from Iso.ext rfl, postLift_trans]

theorem mapLift_difference (f : Q ⟶ R) {Z : Over T} (c d : E.FrameLift Q Z) :
    E.frameDifference R (E.mapLift f c) (E.mapLift f d) = E.frameDifference Q c d :=
  congrArg (E.chartLabel (a := c.1) (b := d.1))
    (postLift_composite (D).F ((D).forget E.universal) (picardIso f) c d)

variable [Smooth J.X.hom]

theorem mapLift_translate (f : Q ⟶ R) {Z : Over T} (g : Z.left ⟶ (M).X)
    (c : E.FrameLift Q Z) :
    E.mapLift f (E.translateLift Q g c) = E.translateLift R g (E.mapLift f c) := by
  symm
  rw [translateLift_iff, mapLift_difference, frameDifference_translate]

/-- Transport of frames on the representing schemes. -/
def mapFrameSpace (f : Q ⟶ R) : (E.frameTorsor Q).X ⟶ (E.frameTorsor R).X :=
  (E.frameRep R).homEquiv.symm
    (E.mapLift f (Z := T.iteratedSliceBackward.obj (E.frameTorsor Q).X)
      ((E.frameRep Q).homEquiv (𝟙 _)))

theorem frameRep_mapFrameSpace (f : Q ⟶ R) {Z : Over T.left} (z : Z ⟶ (E.frameTorsor Q).X) :
    (E.frameRep R).homEquiv (z ≫ E.mapFrameSpace f) =
      E.mapLift f (Z := T.iteratedSliceBackward.obj Z) ((E.frameRep Q).homEquiv z) := by
  rw [(E.frameRep R).homEquiv_comp, mapFrameSpace, Equiv.apply_symm_apply]
  refine (postLift_restrict (D).F ((D).forget E.universal) (picardIso f)
    (T.iteratedSliceBackward.map z) ((E.frameRep Q).homEquiv (𝟙 _))).trans ?_
  have h := (E.frameRep Q).homEquiv_comp z (𝟙 _)
  rw [Category.comp_id] at h
  exact congrArg (E.mapLift f (Z := T.iteratedSliceBackward.obj Z)) h.symm

theorem mapFrameSpace_id (Q : (D).Under T) : E.mapFrameSpace (𝟙 Q) = 𝟙 _ := by
  apply (E.frameRep Q).homEquiv.injective
  simpa only [Category.id_comp, mapLift_id] using E.frameRep_mapFrameSpace (𝟙 Q) (𝟙 _)

theorem mapFrameSpace_comp (f : Q ⟶ R) (j : R ⟶ S) :
    E.mapFrameSpace (f ≫ j) = E.mapFrameSpace f ≫ E.mapFrameSpace j := by
  apply (E.frameRep S).homEquiv.injective
  rw [frameRep_mapFrameSpace]
  have h := E.frameRep_mapFrameSpace (f ≫ j) (𝟙 _)
  have h' := E.frameRep_mapFrameSpace f (𝟙 _)
  rw [Category.id_comp] at h h'
  rw [h, h', mapLift_comp]

theorem mapFrameSpace_smul (f : Q ⟶ R) {Z : Over T.left}
    (g : Z ⟶ ((baseChange T.hom).obj (M).toGrp).X) (z : Z ⟶ (E.frameTorsor Q).X) :
    (g • z) ≫ E.mapFrameSpace f = g • (z ≫ E.mapFrameSpace f) := by
  apply (E.frameRep R).homEquiv.injective
  rw [frameRep_mapFrameSpace, frameRep_smul, frameRep_smul, frameRep_mapFrameSpace]
  exact E.mapLift_translate f (Z := T.iteratedSliceBackward.obj Z)
    (baseChangePointsEquiv T.hom (M).toGrp Z g) _

theorem mapFrameSpace_frameMap (f : Q ⟶ R) :
    E.mapFrameSpace f ≫ E.frameMap R = E.frameMap Q := by
  rw [comp_frameMap, mapFrameSpace, Equiv.apply_symm_apply]
  rfl

/-- Transport along a Picard arrow induces an isomorphism of frame torsors. -/
def mapFrameTorsor (f : Q ⟶ R) : E.frameTorsor Q ⟶ E.frameTorsor R where
  iso :=
    { hom := E.mapFrameSpace f
      inv := E.mapFrameSpace (picardIso f).inv
      hom_inv_id := by
        rw [← mapFrameSpace_comp, show f ≫ (picardIso f).inv = 𝟙 Q from
          (picardIso f).hom_inv_id, mapFrameSpace_id]
      inv_hom_id := by
        rw [← mapFrameSpace_comp, show (picardIso f).inv ≫ f = 𝟙 R from
          (picardIso f).inv_hom_id, mapFrameSpace_id] }
  equivariant := E.mapFrameSpace_smul f

/-- From unframed Picard torsors to the quotient by change of frame
over a fixed test scheme. -/
def toFrameQuotient (T : Over (Spec (.of Ω))) :
    letI := E.framingAction
    (D).Under T ⥤ QuotientObject.Fiber (M).toGrp E.group.X T := by
  let := E.framingAction
  let := TwistBaseChange.action T.hom (M).toGrp E.group.X
  exact
    { obj := fun Q => E.frameQuotientObject Q
      map := fun f => ⟨E.mapFrameTorsor f, E.mapFrameSpace_frameMap f⟩
      map_id := fun Q => QuotientObject.Hom.ext
        (FppfTorsor.Hom.ext (Iso.ext (E.mapFrameSpace_id Q)))
      map_comp := fun f j => QuotientObject.Hom.ext
        (FppfTorsor.Hom.ext (Iso.ext (E.mapFrameSpace_comp f j))) }

end Langlands.Ngo.Hitchin.RigidifiedRepresentation
