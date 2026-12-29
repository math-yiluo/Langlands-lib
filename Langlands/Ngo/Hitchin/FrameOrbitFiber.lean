import Langlands.Ngo.Hitchin.FrameOrbitCover
import Langlands.Ngo.Hitchin.FrameActionChart
import Langlands.AlgebraicGeometry.Stacks.SchemeAtlas
import Langlands.CategoryTheory.Sites.PseudofunctorPointFiberAtlasRestriction

/-! # The point fibre of a restricted framed chart over the universal family -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme
open Langlands.AlgebraicGeometry.Stacks
open Langlands.AlgebraicGeometry.AlgebraicSpace (schemeYoneda)
open Langlands.CategoryTheory.PseudofunctorPointFiber
open Langlands.CategoryTheory.PseudofunctorPointFiberAtlasRestriction

namespace Langlands.Ngo.Hitchin.RigidifiedRepresentation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

section
variable {B : Scheme.{u}} (F : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u+1,u+1})
  {U V N : Over B} (i : U ⟶ V) (A : F.obj (.mk (op V)))
  (φ : ∀ {Y : Over B} (a b : Y ⟶ V),
    ((F.map a.op.toLoc).toFunctor.obj A ⟶ (F.map b.op.toLoc).toFunctor.obj A) → (Y ⟶ N))
  {Z Z' : Over V}

private def restrictedLabel (c : Points F ((F.map i.op.toLoc).toFunctor.obj A) A Z) : Z.left ⟶ N :=
  φ (c.1 ≫ i) Z.hom (atlasComparison F i A c.1 ≪≫ c.2).hom

private lemma restrictedLabel_natural
    (hn : ∀ {Y Y' : Over B} (a b : Y ⟶ V)
      (e : (F.map a.op.toLoc).toFunctor.obj A ⟶ (F.map b.op.toLoc).toFunctor.obj A)
      (v : Y' ⟶ Y) (r s : Y' ⟶ V) (h : v ≫ a = r) (k : v ≫ b = s),
      φ r s (@pullHom _ _ F V V A A Y a b e Y' v r s h k) = v ≫ φ a b e)
    (q : Z' ⟶ Z) (c : Points F ((F.map i.op.toLoc).toFunctor.obj A) A Z) :
    restrictedLabel F i A φ (restrict F _ A q c) = q.left ≫ restrictedLabel F i A φ c := by
  refine (congrArg (fun d : Points F A A Z' => φ d.1 Z'.hom d.2.hom)
    (mapPoints_restrict F i A A q c)).trans ?_
  exact hn (c.1 ≫ i) Z.hom (atlasComparison F i A c.1 ≪≫ c.2).hom q.left _ _ rfl q.w

end

variable {k Ω : Type u} [Field k] [Field Ω] {X : Over (Spec (.of k))} {C : Over X.left}
  {J : CommGroupScheme C.left} {t : Spec (.of Ω) ⟶ Spec (.of k)}
  {p : Parameter X C (Over.mk t)} {x : Over.mk t ⟶ X}
  (E : RigidifiedRepresentation X J p x) {U : Over (Spec (.of Ω))}
  (i : U ⟶ E.group.X)

local notation "D" => markedParameterTests X J p x
local notation "M" => markedGroup X J p x

section
variable {Z Z' : Over E.group.X}

private def scalarLabel {Y : Over (Spec (.of Ω))} (a b : Y ⟶ E.group.X) :
    (E.chartObj a ⟶ E.chartObj b) → (Y ⟶ (M).X) := E.chartLabel (a := a) (b := b)

/-- The new frame in a lift through the restricted chart, compared with the given one. -/
def orbitLabel (c : Points (D).F (E.chartObj i) ((D).forget E.universal) Z) : Z.left ⟶ (M).X :=
  restrictedLabel (D).F i ((D).forget E.universal) E.scalarLabel c

lemma orbitLabel_restrict (q : Z' ⟶ Z) (c : Points (D).F (E.chartObj i) ((D).forget E.universal) Z) :
    E.orbitLabel i (restrict (D).F (E.chartObj i) ((D).forget E.universal) q c) = q.left ≫ E.orbitLabel i c :=
  restrictedLabel_natural (D).F i ((D).forget E.universal) E.scalarLabel E.chartLabel_pullHom q c

variable [Smooth J.X.hom]

private def orbitPair (c : Points (D).F (E.chartObj i) ((D).forget E.universal) Z) : Z.left ⟶ U ⊗ (M).X :=
  lift c.1 (E.orbitLabel i c)

private lemma orbitPair_over (c : Points (D).F (E.chartObj i) ((D).forget E.universal) Z) :
    E.orbitPair i c ≫ E.frameOrbit i = Z.hom := by
  let := E.framingAction
  rw [E.frameOrbit_apply, orbitPair, lift_snd, lift_fst_assoc]
  exact (E.chartArrows (c.1 ≫ i) Z.hom (atlasComparison (D).F i ((D).forget E.universal) c.1 ≪≫ c.2).hom).property

private lemma orbitPair_injective : Function.Injective (E.orbitPair i (Z := Z)) := by
  rintro ⟨a, e⟩ ⟨b, d⟩ h
  have hab : a = b := by simpa only [orbitPair, lift_fst] using congrArg (· ≫ fst U (M).X) h
  subst b
  have hg := congrArg (· ≫ snd U (M).X) h
  simp only [orbitPair, lift_snd] at hg
  have he : (atlasComparison (D).F i ((D).forget E.universal) a ≪≫ e).hom =
      (atlasComparison (D).F i ((D).forget E.universal) a ≪≫ d).hom := E.chartLabel_injective _ _ hg
  have : e = d := Iso.ext ((cancel_epi (atlasComparison (D).F i ((D).forget E.universal) a).hom).mp he)
  subst d
  rfl

private lemma orbitPair_surjective (w : Z.left ⟶ U ⊗ (M).X) (hw : w ≫ E.frameOrbit i = Z.hom) :
    ∃ c : Points (D).F (E.chartObj i) ((D).forget E.universal) Z, E.orbitPair i c = w := by
  let := E.framingAction
  let a := w ≫ fst U (M).X
  let g := w ≫ snd U (M).X
  let s : {h : Z.left ⟶ (M).X // h • (a ≫ i) = Z.hom} :=
    ⟨g, by rw [E.frameOrbit_apply] at hw; simpa only [a, Category.assoc] using hw⟩
  let e := (E.chartArrows (a ≫ i) Z.hom).symm s
  have hg : IsGroupoid ((D).Under Z.left) := FppfTorsor.classifying_isGroupoid _ _
  have : IsIso e := @IsGroupoid.all_isIso _ _ hg _ _ e
  let b := atlasComparison (D).F i ((D).forget E.universal) a
  refine ⟨⟨a, b.symm ≪≫ asIso e⟩, ?_⟩
  apply CartesianMonoidalCategory.hom_ext
  · exact lift_fst _ _
  · rw [orbitPair, lift_snd]
    change E.chartLabel (a := a ≫ i) (b := Z.hom) (b.hom ≫ b.inv ≫ e) = g
    rw [Iso.hom_inv_id_assoc]
    exact congrArg Subtype.val ((E.chartArrows (a ≫ i) Z.hom).apply_symm_apply s)

end

variable [Smooth J.X.hom] {Z Z' : Over E.group.X.left}

private def orbitEval (Z : Over E.group.X.left) (c : PointFiberPoints (D).F (E.chartObj i) ((D).forget E.universal) Z) :
    Z ⟶ Over.mk (E.frameOrbit i).left :=
  Over.homMk (E.orbitPair i (Z := E.group.X.iteratedSliceBackward.obj Z) c).left
    (congrArg Over.Hom.left (E.orbitPair_over i (Z := E.group.X.iteratedSliceBackward.obj Z) c))

private theorem orbitEval_bijective (Z : Over E.group.X.left) :
    Function.Bijective (E.orbitEval i Z) := by
  let Y := E.group.X.iteratedSliceBackward.obj Z
  constructor
  · intro c d h
    apply E.orbitPair_injective i (Z := Y)
    have hleft := congrArg Over.Hom.left h
    exact Over.OverMorphism.ext hleft
  · intro v
    have hv : v.left ≫ (E.frameOrbit i).left = Z.hom := v.w
    let w : Y.left ⟶ U ⊗ (M).X := Over.homMk v.left (by
      change v.left ≫ _ = Z.hom ≫ E.group.X.hom
      rw [← hv, Category.assoc, Over.w])
    have hw : w ≫ E.frameOrbit i = Y.hom := Over.OverMorphism.ext hv
    obtain ⟨c, hc⟩ := E.orbitPair_surjective i (Z := Y) w hw
    have hleft := congrArg Over.Hom.left hc
    exact ⟨c, Over.OverMorphism.ext hleft⟩

private theorem orbitEval_natural (q : Z' ⟶ Z) (c : PointFiberPoints (D).F (E.chartObj i) ((D).forget E.universal) Z) :
    E.orbitEval i Z' ((pointFiberPresheaf (D).F (E.chartObj i) ((D).forget E.universal)).map q.op c) =
      q ≫ E.orbitEval i Z c := by
  let g := E.group.X.iteratedSliceBackward.map q
  have h : E.orbitPair i (restrict (D).F (E.chartObj i) ((D).forget E.universal) g c) =
      g.left ≫ E.orbitPair i (Z := E.group.X.iteratedSliceBackward.obj Z) c := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [orbitPair, Category.assoc, lift_fst, restrict]
    · simp only [orbitPair, Category.assoc, lift_snd, E.orbitLabel_restrict]
  have hleft := congrArg Over.Hom.left h
  exact Over.OverMorphism.ext hleft

/-- The pullback of the restricted chart along the universal framed family is the orbit map. -/
def orbitFiberIso :
    (schemeYoneda E.group.X.left).obj (Over.mk (E.frameOrbit i).left) ≅
      pointFiberPresheaf (D).F (E.chartObj i) ((D).forget E.universal) :=
  Iso.symm (NatIso.ofComponents
    (fun Z => ((Equiv.ofBijective _ (E.orbitEval_bijective i Z.unop)).trans
      Equiv.ulift.symm).toIso) (by
      intro Z W v
      apply ConcreteCategory.hom_ext
      intro c
      exact congrArg ULift.up (E.orbitEval_natural i v.unop c)))

end Langlands.Ngo.Hitchin.RigidifiedRepresentation
