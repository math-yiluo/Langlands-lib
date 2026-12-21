import Langlands.Ngo.Hitchin.PicardActionCoherence
import Langlands.Ngo.Hitchin.PicardPointComponents
import Langlands.Ngo.Hitchin.RigidifiedComponentsProof

/-! # The action on field fibres and the role of the frame -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.Stacks
open Langlands.AlgebraicGeometry.ComponentConstant (representative)

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {B : Scheme.{u}} (X : Over B) {A : Over B} {C : Over X.left}
  (J : CommGroupScheme C.left) (a : Parameter X C A) (x : A ⟶ X)
  {k : Type u} [Field k] (s : Spec (CommRingCat.of k) ⟶ A.left)

/-- The unframed Picard stack of the specialized group on the test curve. -/
abbrev testPicardStack (T : Over A.left) :=
  bunStack (testCurve X A T) (testCentralizer X J a T).toGrp

theorem testPicardStack_isStack [IsAffineHom J.X.hom] (T : Over A.left) :
    (testPicardStack X J a T).IsStack (Scheme.fppfTopology.over T.left) := by
  have : IsAffineHom (testCentralizer X J a T).X.hom :=
    isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback J.X.hom (testParameter X a T).left) ‹IsAffineHom J.X.hom›
  exact bunStack_isStack _ _

local notation "t" => Over.mk s
local notation "Y" => testCurve X A t
local notation "H" => testCentralizer X J a t
local notation "c" => testParameter X a t
local notation "y" => testProjection A t ≫ x
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

/-- Forget the frame and view the resulting torsor as a point of the stack. -/
def unframePoint : rigidifiedFiber X J a x t ⥤ (testPicardStack X J a t).obj (.mk (op pt)) :=
  FramedTorsor.forget (H).toGrp (markedTest X y) ⋙ (picardPointEquivalence Y H).inverse

theorem unframePoint_change (g : pt ⟶ (markedGroup X J c y).X) :
    changeFraming X J c y g ⋙ unframePoint X J a x s = unframePoint X J a x s := rfl

/-- Over an algebraically closed field a centralizer torsor can be framed at the mark. -/
theorem unframePoint_essSurj [Smooth J.X.hom] [IsAlgClosed k] :
    (unframePoint X J a x s).EssSurj := by
  constructor
  intro P
  let R := (picardPointEquivalence Y H).functor.obj P
  let Q := R.pullback (mark X y)
  have : Smooth (H).X.hom := centralizer_smooth X J c
  let z := (Q.X.hom.surjective (IsLocalRing.closedPoint k)).choose
  let r := (framingEquiv X J c y R).symm (representative Q.X (.mk z))
  exact ⟨⟨R, r⟩, ⟨((picardPointEquivalence Y H).unitIso.app P).symm⟩⟩

section Action
variable {X J} {G : GroupScheme X.left} {V : Over X.left} [b : ModObj G.X V]
  {χ : V ⟶ C} (E : StabilizerEvaluation (G := G) b χ J.toGrp)
  [IsAffineHom G.X.hom] [IsAffineHom J.X.hom] (h : HiggsPair.Invariant G χ)

/-- Evaluate a point of the specialized stack on the curve, then twist the pair. -/
def geometricPicardAction :
    (testPicardStack X J a t).obj (.mk (op pt)) × HiggsFiber X c χ h ⥤ HiggsFiber X c χ h :=
  ((picardPointEquivalence Y H).functor.prod (𝟭 _)) ⋙ picardAction E c h

/-- On a framed point the twist is canonically the twist by its underlying torsor. -/
def unframeTwistIso (R : rigidifiedFiber X J a x t) (P : HiggsFiber X c χ h) :
    (geometricPicardAction a s E h).obj ((unframePoint X J a x s).obj R, P) ≅
      P.twist E R.torsor :=
  (picardAction E c h).mapIso (Iso.prod ((picardPointEquivalence Y H).counitIso.app R.torsor)
    (Iso.refl P))

end Action

namespace RigidifiedRepresentation
variable {X J a x} (R : RigidifiedRepresentation X J a x)

/-- The arrows of the unframed groupoid between two lifts are exactly the changes
of frame taking one classifying point to the other. This holds over every test. -/
def arrowEquiv {T : Over A.left} (P Q : rigidifiedFiber X J a x T) :
    (P.torsor ⟶ Q.torsor) ≃ {g : Over.mk (𝟙 T.left) ⟶
      (markedGroup X J (testParameter X a T) (testProjection A T ≫ x)).X //
      R.point ((changeFraming X J (testParameter X a T) (testProjection A T ≫ x) g).obj P) =
        R.point Q} := by
  let e := framingGroupEquiv X J (testParameter X a T) (testProjection A T ≫ x)
  let F := changeFraming X J (testParameter X a T) (testProjection A T ≫ x)
  have step (f : P.torsor ⟶ Q.torsor) : ∃! g, ∃ i : (F g).obj P ⟶ Q, i.torsorMap = f := by
    obtain ⟨d, hd, hu⟩ := P.existsUnique_translate Q f
    refine ⟨e.symm d, ⟨⟨f, ?_⟩, rfl⟩, ?_⟩
    · change (e (e.symm d) • P.frame) ≫ f.iso.hom = Q.frame
      rw [e.apply_symm_apply, f.equivariant, hd]
    · rintro g ⟨i, rfl⟩
      apply e.injective
      rw [e.apply_symm_apply]
      apply hu
      rw [← i.torsorMap.equivariant]
      exact i.comm
  let toPoint (f : P.torsor ⟶ Q.torsor) := (step f).exists.choose
  have lift (f : P.torsor ⟶ Q.torsor) : ∃ i : (F (toPoint f)).obj P ⟶ Q, i.torsorMap = f :=
    (step f).exists.choose_spec
  refine Equiv.ofBijective (fun f => ⟨toPoint f, (R.point_eq_iff _ _).mpr
    ⟨asIso (lift f).choose⟩⟩) ⟨?_, ?_⟩
  · intro f g h
    have he : toPoint f = toPoint g := congrArg Subtype.val h
    obtain ⟨i, hi⟩ := lift f
    obtain ⟨j, hj⟩ := lift g
    revert hi i
    rw [he]
    intro i hi
    exact hi.symm.trans ((congrArg FramedTorsor.Hom.torsorMap ((R.thin T _ _).elim i j)).trans hj)
  · rintro ⟨g, hg⟩
    obtain ⟨i⟩ := (R.point_eq_iff _ _).mp hg
    exact ⟨i.hom.torsorMap, Subtype.ext ((step _).unique (lift _) ⟨i.hom, rfl⟩)⟩

/-- Identification of components of the geometric representing group with topological
components of the stack of torsors, with its value on each framed torsor. -/
theorem stackComponents [Smooth J.X.hom] [GeometricallyConnected (markedGroup X J a x).X.hom]
    [IsAlgClosed k] (h : HasLocallyFiniteTypeSmoothSchemeAtlas (testPicardStack X J a t)) :
    ∃ e : _root_.ConnectedComponents (pullback s R.group.X.hom : Scheme) ≃
          pointComponents (picardIsoClasses Y H),
      ∀ P : rigidifiedFiber X J a x t, e (R.component P) =
        picardPointComponentsEquiv Y H h (picardClass Y H P.torsor) := by
  obtain ⟨e, he⟩ := rigidifiedComponents B X A C J a x R k s
  exact ⟨e.trans (picardPointComponentsEquiv Y H h), fun P => congrArg (picardPointComponentsEquiv Y H h) (he P)⟩

end RigidifiedRepresentation
end Langlands.Ngo.Hitchin
