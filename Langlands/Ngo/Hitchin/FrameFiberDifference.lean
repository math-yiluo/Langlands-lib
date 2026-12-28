import Langlands.Ngo.Hitchin.FrameActionChart
import Langlands.CategoryTheory.Sites.PseudofunctorSquareGluing

/-! # Difference of two lifts to the framed Picard atlas -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme
open Langlands.CategoryTheory.PseudofunctorPointFiber
open Langlands.CategoryTheory.PseudofunctorSquareGluing (pullHom_comp' pullIso_symm)

namespace Langlands.Ngo.Hitchin.RigidifiedRepresentation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

section
variable {B : Scheme.{u}} (F : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u+1,u+1})
  {U T : Over B} (A : F.obj (.mk (op U))) (Q : F.obj (.mk (op T)))
  {Z Z' : Over T}

private lemma restrict_composite (q : Z' ⟶ Z) (c d : Points F A Q Z) :
    (restrict F A Q q c).2.hom ≫ (restrict F A Q q d).2.inv =
      @pullHom _ _ F U U A A Z.left c.1 d.1 (c.2.hom ≫ d.2.inv) Z'.left q.left
        (q.left ≫ c.1) (q.left ≫ d.1) rfl rfl := by
  have hi := congrArg Iso.hom (pullIso_symm (F := F) (M₁ := A) (M₂ := Q)
    (f₁ := d.1) (f₂ := Z.hom) d.2 q.left (q.left ≫ d.1) Z'.hom rfl q.w)
  refine (congrArg ((restrict F A Q q c).2.hom ≫ ·) hi).trans ?_
  exact (pullHom_comp' (F := F) (M₁ := A) (M₂ := Q) (M₃ := A)
    (f₁ := c.1) (f₂ := Z.hom) (f₃ := d.1) c.2.hom d.2.inv q.left
    (q.left ≫ c.1) Z'.hom (q.left ≫ d.1) rfl q.w rfl).symm

private def liftedLabel {S : Scheme.{u}} (L : MarkedTests B S) (P : L.Framed U)
    (R : L.Under T) {N : Over B}
    (φ : ∀ {Y : Over B} (a b : Y ⟶ U),
      (L.forget (L.restrict a P) ⟶ L.forget (L.restrict b P)) → (Y ⟶ N))
    (c d : Points L.F (L.forget P) R Z) : Z.left ⟶ N :=
  φ c.1 d.1 (c.2.hom ≫ d.2.inv)

private lemma restrict_label {S : Scheme.{u}} (L : MarkedTests B S) (P : L.Framed U)
    (R : L.Under T) {N : Over B}
    (φ : ∀ {Y : Over B} (a b : Y ⟶ U),
      (L.forget (L.restrict a P) ⟶ L.forget (L.restrict b P)) → (Y ⟶ N))
    (hn : ∀ {Y Y' : Over B} (a b : Y ⟶ U) (e : L.forget (L.restrict a P) ⟶ L.forget (L.restrict b P))
      (v : Y' ⟶ Y) (r s : Y' ⟶ U) (h : v ≫ a = r) (k : v ≫ b = s),
      φ r s (@pullHom _ _ L.F U U (L.forget P) (L.forget P) Y a b e Y' v r s h k) = v ≫ φ a b e)
    (q : Z' ⟶ Z) (c d : Points L.F (L.forget P) R Z) :
    liftedLabel L P R φ (restrict L.F (L.forget P) R q c) (restrict L.F (L.forget P) R q d) =
      q.left ≫ liftedLabel L P R φ c d := by
  unfold liftedLabel
  refine (congrArg (φ (q.left ≫ c.1) (q.left ≫ d.1))
    (restrict_composite L.F (L.forget P) R q c d)).trans ?_
  exact hn c.1 d.1 _ q.left _ _ rfl rfl

end

variable {k Ω : Type u} [Field k] [Field Ω] {X : Over (Spec (.of k))} {C : Over X.left}
  {J : CommGroupScheme C.left} {t : Spec (.of Ω) ⟶ Spec (.of k)}
  {p : Parameter X C (Over.mk t)} {x : Over.mk t ⟶ X}
  (E : RigidifiedRepresentation X J p x) {T : Over (Spec (.of Ω))}

local notation "D" => markedParameterTests X J p x
local notation "M" => markedGroup X J p x

variable (Q : (markedParameterTests X J p x).Under T) {Z Z' : Over T}

/-- A lift of the unframed object over a test over its base, including
the identifying isomorphism. -/
abbrev FrameLift (Z : Over T) := Points (D).F ((D).forget E.universal) Q Z

/-- Scalar taking the first lift to the second, read on the composite
through the common unframed object. -/
def frameDifference (c d : E.FrameLift Q Z) : Z.left ⟶ (M).X :=
  E.chartLabel (a := c.1) (b := d.1) (c.2.hom ≫ d.2.inv)

@[simp] theorem frameDifference_self (c : E.FrameLift Q Z) : E.frameDifference Q c c = 1 := by
  unfold frameDifference
  rw [Iso.hom_inv_id]
  exact label_id (E.frameAt c.1)

theorem frameDifference_trans (c d e : E.FrameLift Q Z) :
    E.frameDifference Q c e = E.frameDifference Q d e * E.frameDifference Q c d := by
  have h := label_comp (E.frameAt c.1) (E.frameAt d.1) (E.frameAt e.1)
    (c.2.hom ≫ d.2.inv) (d.2.hom ≫ e.2.inv)
  rw [Category.assoc, Iso.inv_hom_id_assoc] at h
  exact h

private def arrowLabel {Y : Over (Spec (.of Ω))} (a b : Y ⟶ E.group.X) :
    ((D).forget ((D).restrict a E.universal) ⟶ (D).forget ((D).restrict b E.universal)) →
      (Y ⟶ (M).X) := E.chartLabel (a := a) (b := b)

private def liftDifference (c d : E.FrameLift Q Z) : Z.left ⟶ (M).X :=
  liftedLabel (D) E.universal Q E.arrowLabel c d

set_option maxHeartbeats 150000 in
private lemma liftDifference_natural (q : Z' ⟶ Z) (c d : E.FrameLift Q Z) :
    E.liftDifference Q (restrict (D).F ((D).forget E.universal) Q q c)
      (restrict (D).F ((D).forget E.universal) Q q d) = q.left ≫ E.liftDifference Q c d :=
  restrict_label (D) E.universal Q E.arrowLabel E.chartLabel_pullHom q c d

set_option maxHeartbeats 150000 in
private lemma liftDifference_eq (c d : E.FrameLift Q Z) :
    E.liftDifference Q c d = E.frameDifference Q c d := rfl

theorem frameDifference_natural (q : Z' ⟶ Z) (c d : E.FrameLift Q Z) :
    E.frameDifference Q (restrict (D).F ((D).forget E.universal) Q q c)
      (restrict (D).F ((D).forget E.universal) Q q d) = q.left ≫ E.frameDifference Q c d := by
  rw [← liftDifference_eq, ← liftDifference_eq, liftDifference_natural]

variable [Smooth J.X.hom]

theorem frameDifference_smul (c d : E.FrameLift Q Z) :
    letI := E.framingAction
    E.frameDifference Q c d • c.1 = d.1 :=
  (E.chartArrows c.1 d.1 (c.2.hom ≫ d.2.inv)).property

private theorem frameDifference_injective (c : E.FrameLift Q Z) :
    Function.Injective (E.frameDifference Q c) := by
  let := E.framingAction
  rintro ⟨a, i⟩ ⟨b, j⟩ h
  have hab : a = b := (E.frameDifference_smul Q c ⟨a, i⟩).symm.trans
    ((congrArg (fun g : Z.left ⟶ (M).X => g • c.1) h).trans
      (E.frameDifference_smul Q c ⟨b, j⟩))
  subst b
  have he : c.2.hom ≫ i.inv = c.2.hom ≫ j.inv := E.chartLabel_injective c.1 a h
  have hi : i.symm = j.symm := Iso.ext ((cancel_epi c.2.hom).mp he)
  have : i = j := congrArg Iso.symm hi
  subst j
  rfl

private theorem frameDifference_surjective (c : E.FrameLift Q Z) :
    Function.Surjective (E.frameDifference Q c) := by
  let := E.framingAction
  intro g
  let b := g • c.1
  let s : {h : Z.left ⟶ (M).X // h • c.1 = b} := ⟨g, rfl⟩
  let e := (E.chartArrows c.1 b).symm s
  have hg : IsGroupoid ((D).Under Z.left) := FppfTorsor.classifying_isGroupoid _ _
  have : IsIso e := @IsGroupoid.all_isIso _ _ hg _ _ e
  refine ⟨⟨b, (asIso e).symm ≪≫ c.2⟩, ?_⟩
  change E.chartLabel (a := c.1) (b := b) (c.2.hom ≫ c.2.inv ≫ e) = g
  rw [Iso.hom_inv_id_assoc]
  exact congrArg Subtype.val ((E.chartArrows c.1 b).apply_symm_apply s)

/-- From a chosen lift, every scalar determines exactly one lift. -/
def differenceEquiv (c : E.FrameLift Q Z) : E.FrameLift Q Z ≃ (Z.left ⟶ (M).X) :=
  Equiv.ofBijective _ ⟨E.frameDifference_injective Q c, E.frameDifference_surjective Q c⟩

end Langlands.Ngo.Hitchin.RigidifiedRepresentation
