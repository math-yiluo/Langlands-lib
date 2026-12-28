import Langlands.Ngo.Hitchin.MarkingMap
import Langlands.Ngo.Hitchin.RigidifiedGroupFunctor
import Langlands.GroupScheme.SchemeActionOfPointLaws

/-! # Change of frame as an action on the rigidified Picard group -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

namespace Langlands.Ngo.Hitchin
namespace FramedTorsor
variable {S : Scheme.{u}} {H : GroupScheme S} {Z : Over S}
  (P Q R : FramedTorsor H Z)

/-- Scalar taking the transported frame of `P` to the frame of `Q`. -/
def scalar (e : P.torsor ⟶ Q.torsor) : Z ⟶ H.X :=
  Q.torsor.difference (P.frame ≫ e.iso.hom) Q.frame

theorem scalar_eq_iff (e : P.torsor ⟶ Q.torsor) (g : Z ⟶ H.X) :
    P.scalar Q e = g ↔ (g • P.frame) ≫ e.iso.hom = Q.frame := by
  rw [e.equivariant]
  exact ⟨fun h => h ▸ Q.torsor.difference_smul _ _, Q.torsor.difference_eq⟩

@[simp] theorem scalar_id : P.scalar P (𝟙 _) = 1 := by
  apply (P.scalar_eq_iff _ _ _).mpr
  rw [one_smul]
  exact Category.comp_id _

theorem scalar_comp (e : P.torsor ⟶ Q.torsor) (f : Q.torsor ⟶ R.torsor) :
    P.scalar R (e ≫ f) = Q.scalar R f * P.scalar Q e := by
  apply (P.scalar_eq_iff _ _ _).mpr
  change _ ≫ e.iso.hom ≫ f.iso.hom = _
  rw [mul_smul, ← Category.assoc, e.equivariant, (P.scalar_eq_iff Q e _).mp rfl]
  exact (Q.scalar_eq_iff R f _).mp rfl

theorem scalar_injective (ht : ∀ L : FramedTorsor H Z, Subsingleton (L ⟶ Q)) :
    Function.Injective (P.scalar Q) := by
  intro e f h
  let a : P.scalar Q e • P ⟶ Q := ⟨e, (P.scalar_eq_iff Q e _).mp rfl⟩
  let b : P.scalar Q e • P ⟶ Q := ⟨f, (P.scalar_eq_iff Q f _).mp h.symm⟩
  exact congrArg (fun v : P.scalar Q e • P ⟶ Q => v.torsorMap) ((ht _).elim a b)

variable [IsCommMonObj H.X] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]

/-- Contracting against the trivial torsor framed by `g` translates a frame by `g`. -/
def translateUnit (g : Z ⟶ H.X) (D : ContractedProduct (trivial H) P.torsor) :
    g • P ⟶ (FramedTorsor.mk (trivial H) g).product P D where
  torsorMap := D.unitHom (1 : 𝟙_ (Over S) ⟶ H.X)
  comm := by
    rw [D.comp_unitHom]
    change lift (toUnit Z ≫ (1 : 𝟙_ (Over S) ⟶ H.X)) (g • P.frame) ≫ D.q =
      lift g P.frame ≫ D.q
    rw [MonObj.comp_one, ← D.balanced]
    exact congrArg (fun a : Z ⟶ H.X => lift a P.frame ≫ D.q) (mul_one g)

end FramedTorsor

namespace RigidifiedRepresentation
open Framing
variable {k Ω : Type u} [Field k] [Field Ω] {X : Over (Spec (.of k))} {C : Over X.left}
  {J : CommGroupScheme C.left} [Smooth J.X.hom] {t : Spec (.of Ω) ⟶ Spec (.of k)}
  {p : Parameter X C (Over.mk t)} {x : Over.mk t ⟶ X}
  (E : RigidifiedRepresentation X J p x) {T : Over (Spec (.of Ω))}

local notation "M" => markedGroup X J p x
local notation "F" => rigidifiedFiber X J p x
attribute [local instance] testSmooth commTest flatTest lfpTest

open private frameMap frameMap_comp frameMap_monoid from Langlands.Ngo.Hitchin.MarkingMap

/-- Send a value at the mark to the corresponding frame on the unit object. -/
def markingMap : (M).X ⟶ E.group.X := frameMap E

theorem markingMap_apply (g : T ⟶ (M).X) :
    g ≫ E.markingMap = E.point (framedUnit X J p x g) :=
  frameMap_comp E T g

theorem markingMap_isMonHom : IsMonHom E.markingMap := frameMap_monoid E

private def actionMap : (M).X ⊗ E.group.X ⟶ E.group.X :=
  (fst _ _ ≫ E.markingMap) * snd _ _

private lemma lift_actionMap (g : T ⟶ (M).X) (z : T ⟶ E.group.X) :
    lift g z ≫ E.actionMap = (g ≫ E.markingMap) * z := by
  rw [actionMap, MonObj.comp_mul, lift_fst_assoc, lift_snd]

/-- The scheme action of the marked group by change of frame. -/
@[instance_reducible] def framingAction : ModObj (M).X E.group.X :=
  schemeActionOfPointLaws (H := (M).toGrp) E.actionMap (by
    intro U z
    have := E.markingMap_isMonHom
    rw [lift_actionMap, MonObj.one_comp, one_mul]) (by
    intro U g h z
    have := E.markingMap_isMonHom
    rw [lift_actionMap, lift_actionMap, lift_actionMap, MonObj.mul_comp, mul_assoc])

theorem framingAction_apply (g : T ⟶ (M).X) (z : T ⟶ E.group.X) :
    letI := E.framingAction
    g • z = (g ≫ E.markingMap) * z := E.lift_actionMap g z

/-- Points of the marked group in the coordinates of the framed groupoid. -/
abbrev frameScalar (X : Over (Spec (.of k))) {C : Over X.left} (J : CommGroupScheme C.left)
    (p : Parameter X C (Over.mk t)) (x : Over.mk t ⟶ X) (T : Over (Spec (.of Ω))) :
    (T ⟶ (markedGroup X J p x).X) ≃*
      (testMark X x T ⟶ ((GroupScheme.baseChange ((parameterTests X p).obj T).hom).obj J.toGrp).X) :=
  frameEquiv X J p x T

theorem point_translate (g : T ⟶ (M).X) (P : F T) :
    letI := E.framingAction
    E.point (frameScalar X J p x T g • P) = g • E.point P := by
  let := E.framingAction
  rw [E.framingAction_apply, E.markingMap_apply]
  obtain ⟨D, hD⟩ := E.product T (framedUnit X J p x g) P
  refine Eq.trans ?_ hD
  exact (E.point_eq_iff _ _).mpr (Groupoid.isIsomorphic_iff_nonempty_hom.mpr
    ⟨P.translateUnit (frameScalar X J p x T g) D⟩)

variable (P Q R : rigidifiedFiber X J p x T)

section
omit [Smooth J.X.hom]

/-- The unique change of frame attached to an unframed arrow, as a point
of the original group scheme at the mark. -/
def frameLabel (e : P.torsor ⟶ Q.torsor) : T ⟶ (M).X :=
  (frameScalar X J p x T).symm (P.scalar Q e)

theorem frameLabel_eq_iff (e : P.torsor ⟶ Q.torsor) (g : T ⟶ (M).X) :
    frameLabel P Q e = g ↔
      (frameScalar X J p x T g • P.frame) ≫ e.iso.hom = Q.frame := by
  rw [frameLabel, MulEquiv.symm_apply_eq, P.scalar_eq_iff]

@[simp] theorem frameLabel_id : frameLabel P P (𝟙 _) = 1 := by
  rw [frameLabel, FramedTorsor.scalar_id, map_one]

theorem frameLabel_comp (e : P.torsor ⟶ Q.torsor) (f : Q.torsor ⟶ R.torsor) :
    frameLabel P R (e ≫ f) = frameLabel Q R f * frameLabel P Q e := by
  rw [frameLabel, FramedTorsor.scalar_comp, map_mul]
  rfl

end

theorem frameLabel_smul (e : P.torsor ⟶ Q.torsor) :
    letI := E.framingAction
    frameLabel P Q e • E.point P = E.point Q := by
  let := E.framingAction
  rw [← E.point_translate, E.point_eq_iff]
  exact Groupoid.isIsomorphic_iff_nonempty_hom.mpr ⟨⟨e, (frameLabel_eq_iff P Q e _).mp rfl⟩⟩

/-- Unframed arrows are exactly the scalars carrying one framed point to
the other, including all stabilizers. -/
def frameArrows :
    letI := E.framingAction
    (P.torsor ⟶ Q.torsor) ≃ {g : T ⟶ (M).X // g • E.point P = E.point Q} := by
  letI := E.framingAction
  refine Equiv.ofBijective (fun e => ⟨frameLabel P Q e, E.frameLabel_smul P Q e⟩) ⟨?_, ?_⟩
  · intro e f h
    apply P.scalar_injective Q (fun L => E.thin T L Q)
    exact (frameScalar X J p x T).symm.injective (congrArg Subtype.val h)
  · rintro ⟨g, hg⟩
    rw [← E.point_translate, E.point_eq_iff] at hg
    obtain ⟨e⟩ := Groupoid.isIsomorphic_iff_nonempty_hom.mp hg
    exact ⟨e.torsorMap, Subtype.ext ((frameLabel_eq_iff P Q _ g).mpr e.comm)⟩

end RigidifiedRepresentation
end Langlands.Ngo.Hitchin
