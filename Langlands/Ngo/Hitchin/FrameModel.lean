import Langlands.Ngo.Hitchin.FrameSheaf
import Langlands.GroupScheme.TorsorTwistMap
import Langlands.GroupScheme.TorsorTwistDescent

/-! # Realizing relative frames and evaluating the universal frame -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.AlgebraicGeometry.AlgebraicSpace
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable {S : Scheme.{u}} {G H : GroupScheme S} {Z : Over S} [ModObj G.X Z]
  {P : QuotientObject G Z} (A : RegularAction P H) (Q : QuotientObject G Z)

/-- A scheme torsor representing relative frames with their translation action. -/
structure FrameModel where
  R : FppfTorsor H
  rep : (frameSubfunctor P Q).toFunctor.RepresentableBy R.X
  smul : ∀ {T : Over S} (h : T ⟶ H.X) (r : T ⟶ R.X),
    rep.homEquiv (h • r) = A.act h (rep.homEquiv r)

/-- Representability over the whole base comes from fppf sheaf torsor descent. -/
theorem RegularAction.hasModel [IsAffineHom H.X.hom] [Flat H.X.hom]
    [LocallyOfFinitePresentation H.X.hom] (e : LocallyRelated P Q) : Nonempty (FrameModel A Q) := by
  obtain ⟨X, _, hf, hl, hs, ⟨r⟩⟩ := PresheafTorsor.Fppf.representabilityStatement H (A.frameTorsor Q e)
  exact ⟨⟨(A.frameAction Q).realize r, r, fun h x => (A.frameAction Q).realize_smul r h x⟩⟩

namespace FrameModel

variable {A Q} (D : FrameModel A Q) {T V : Over S}

/-- Apply a frame to a point of the reference bundle. -/
def eval (r : T ⟶ D.R.X) (p : T ⟶ P.P.X) : T ⟶ Q.P.X :=
  (Frame.family (D.rep.homEquiv r)).val (𝟙 T) p

lemma eval_comp (i : V ⟶ T) (r : T ⟶ D.R.X) (p : V ⟶ P.P.X) :
    D.eval (i ≫ r) p = (Frame.family (D.rep.homEquiv r)).val i p := by
  rw [eval, D.rep.homEquiv_comp]
  change (Frame.family (D.rep.homEquiv r)).val (𝟙 V ≫ i) p = _
  rw [Category.id_comp]

lemma naturality (i : V ⟶ T) (r : T ⟶ D.R.X) (p : T ⟶ P.P.X) :
    i ≫ D.eval r p = D.eval (i ≫ r) (i ≫ p) := by
  rw [D.eval_comp, eval, Twist.Family.naturality, Category.comp_id]

lemma field (r : T ⟶ D.R.X) (p : T ⟶ P.P.X) : D.eval r p ≫ Q.a.hom = p ≫ P.a.hom :=
  Frame.field (D.rep.homEquiv r) _ _

lemma equivariant (g : T ⟶ G.X) (r : T ⟶ D.R.X) (p : T ⟶ P.P.X) :
    D.eval r (g • p) = g • D.eval r p := Twist.Family.equivariant _ _ _ _

lemma translate (h : T ⟶ H.X) (r : T ⟶ D.R.X) (p : T ⟶ P.P.X) :
    D.eval (h • r) p = D.eval r (A.action.act h⁻¹ p) := by
  rw [eval, D.smul]
  change D.eval r (A.action.act (𝟙 T ≫ h)⁻¹ p) = _
  rw [Category.id_comp]

lemma invariant (h : T ⟶ H.X) (r : T ⟶ D.R.X) (p : T ⟶ P.P.X) :
    D.eval (h • r) (A.action.act h p) = D.eval r p := by
  rw [D.translate, ← A.action.act_mul, inv_mul_cancel, A.action.act_one]

lemma bijective (r : T ⟶ D.R.X) : Function.Bijective (D.eval r) :=
  Frame.bijective (D.rep.homEquiv r) (𝟙 T)

/-- A map into the scheme of frames is determined by evaluation on all tests. -/
lemma ext {r s : T ⟶ D.R.X}
    (e : ∀ {V : Over S} (i : V ⟶ T) (p : V ⟶ P.P.X), D.eval (i ≫ r) p = D.eval (i ≫ s) p) :
    r = s := by
  apply D.rep.homEquiv.injective
  apply Subtype.ext
  apply Twist.Family.ext
  funext V i p
  simpa only [D.eval_comp] using e i p

/-- A natural equivariant rule for the images of points uniquely specifies a
map of torsors into the relative frames. -/
theorem existsUnique_hom (R : FppfTorsor H)
    (a : ∀ {T : Over S}, (T ⟶ R.X) → (T ⟶ P.P.X) → (T ⟶ Q.P.X))
    (hn : ∀ {T V : Over S} (i : V ⟶ T) (r : T ⟶ R.X) (p : T ⟶ P.P.X),
      i ≫ a r p = a (i ≫ r) (i ≫ p))
    (hf : ∀ {T : Over S} (r : T ⟶ R.X) (p : T ⟶ P.P.X), a r p ≫ Q.a.hom = p ≫ P.a.hom)
    (hg : ∀ {T : Over S} (g : T ⟶ G.X) (r : T ⟶ R.X) (p : T ⟶ P.P.X),
      a r (g • p) = g • a r p)
    (hh : ∀ {T : Over S} (h : T ⟶ H.X) (r : T ⟶ R.X) (p : T ⟶ P.P.X),
      a (h • r) (A.action.act h p) = a r p) :
    ∃! f : R ⟶ D.R, ∀ {T : Over S} (r : T ⟶ R.X) (p : T ⟶ P.P.X),
      D.eval (r ≫ f.iso.hom) p = a r p := by
  let x : Twist.Family P.P Q.P R.X := ⟨a, hn, fun r g p => hg g r p⟩
  let y : Frame P Q R.X := ⟨x, fun r p => hf r p⟩
  let f := D.rep.homEquiv.symm y
  have ef {T : Over S} (r : T ⟶ R.X) (p : T ⟶ P.P.X) : D.eval (r ≫ f) p = a r p := by
    rw [D.eval_comp, show D.rep.homEquiv f = y from D.rep.homEquiv.apply_symm_apply _]
  have eqv {T : Over S} (h : T ⟶ H.X) (r : T ⟶ R.X) : (h • r) ≫ f = h • (r ≫ f) := by
    apply D.ext
    intro V i p
    rw [← Category.assoc, ModObj.comp_smul, ModObj.comp_smul, D.translate, ← Category.assoc,
      ef, ef, ← hh (i ≫ h) (i ≫ r) (A.action.act (i ≫ h)⁻¹ p), ← A.action.act_mul,
      mul_inv_cancel, A.action.act_one]
  let u : R.EquivariantMap D.R.X := ⟨f, eqv⟩
  refine ⟨u.toHom, fun r p => ef r p, ?_⟩
  intro g eg
  apply Hom.ext
  apply Iso.ext
  apply D.ext
  intro V i p
  exact (eg i p).trans (ef i p).symm

/-- Evaluation as a scheme morphism. -/
def evaluation : D.R.X ⊗ P.P.X ⟶ Q.P.X := D.eval (fst _ _) (snd _ _)

@[reassoc] lemma lift_evaluation (r : T ⟶ D.R.X) (p : T ⟶ P.P.X) :
    lift r p ≫ D.evaluation = D.eval r p := by
  rw [evaluation, D.naturality, lift_fst, lift_snd]

/-- Over a chosen frame, evaluation is an isomorphism of the two bundles. -/
lemma isIso_pair : IsIso (lift (fst D.R.X P.P.X) D.evaluation) := by
  apply isIso_of_yoneda_map_bijective
  intro T
  have eta {X Y : Over S} (z : T ⟶ X ⊗ Y) : lift (z ≫ fst _ _) (z ≫ snd _ _) = z := by
    rw [← comp_lift, lift_fst_snd, Category.comp_id]
  constructor
  · intro a b e
    change a ≫ lift _ _ = b ≫ lift _ _ at e
    rw [comp_lift, comp_lift] at e
    have h := congrArg (· ≫ fst _ _) e
    have k := congrArg (· ≫ snd _ _) e
    rw [lift_fst, lift_fst] at h
    rw [lift_snd, lift_snd, ← eta a, ← eta b, h, D.lift_evaluation, D.lift_evaluation] at k
    exact CartesianMonoidalCategory.hom_ext _ _ h ((D.bijective _).injective k)
  · intro z
    obtain ⟨p, hp⟩ := (D.bijective (z ≫ fst _ _)).surjective (z ≫ snd _ _)
    refine ⟨lift (z ≫ fst _ _) p, ?_⟩
    change lift _ _ ≫ lift _ _ = z
    rw [comp_lift, lift_fst, D.lift_evaluation, hp, eta]

/-- The target bundle is the twist of the reference by its relative frames. -/
def twist : letI := A.action; TwistedTorsor D.R P.P := by
  letI := A.action
  refine ⟨Q.P, D.evaluation, ?_, D.isIso_pair, ?_⟩
  · intro T h r p
    rw [D.lift_evaluation, D.lift_evaluation]
    exact D.invariant h r p
  · intro T g r p
    rw [D.lift_evaluation, D.lift_evaluation, D.equivariant]

end FrameModel
end Langlands.Ngo.Hitchin.DiscProduct
