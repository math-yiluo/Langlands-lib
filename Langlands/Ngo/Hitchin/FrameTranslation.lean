import Langlands.Ngo.Hitchin.FrameEquivalence
import Langlands.Ngo.Hitchin.TorsorTranslation

/-! # Transport of relative frames through a twist -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable {S : Scheme.{u}} {G H : GroupScheme S} {Z : Over S} [ModObj G.X Z]
  {P : QuotientObject G Z} (A : RegularAction P H) (R : FppfTorsor H)
  (Q Y : QuotientObject G Z)

/-- A rule on twist representatives. The diagonal relation is expressed using
the stabilizer of a point of the reference with the same field. -/
structure FrameTranslation where
  rep : ∀ {T : Over S}, (T ⟶ R.X) → (T ⟶ Q.P.X) → (T ⟶ Y.P.X)
  naturality : ∀ {T V : Over S} (i : V ⟶ T) (r : T ⟶ R.X) (q : T ⟶ Q.P.X),
    i ≫ rep r q = rep (i ≫ r) (i ≫ q)
  field : ∀ {T : Over S} (r : T ⟶ R.X) (q : T ⟶ Q.P.X), rep r q ≫ Y.a.hom = q ≫ Q.a.hom
  equivariant : ∀ {T : Over S} (g : T ⟶ G.X) (r : T ⟶ R.X) (q : T ⟶ Q.P.X),
    rep r (g • q) = g • rep r q
  invariant : ∀ {T : Over S} (h : T ⟶ H.X) (g : T ⟶ G.X) (r : T ⟶ R.X)
    (p : T ⟶ P.P.X) (q : T ⟶ Q.P.X), q ≫ Q.a.hom = p ≫ P.a.hom →
    g • p = A.action.act h p → rep (h • r) (g • q) = rep r q

namespace FrameTranslation

variable {A R Q Y} (B : FrameTranslation A R Q Y) (D : FrameModel A Q) (E : FrameModel A Y)
  {T V : Over S}

/-- A point of the translating torsor and a frame give a frame on the twist. -/
def pair (r : T ⟶ R.X) (s : T ⟶ D.R.X) : T ⟶ E.R.X := by
  let x : Twist.Family P.P Y.P T := {
    val := fun i p => B.rep (i ≫ r) (D.eval (i ≫ s) p)
    naturality := by
      intro V W i t p
      rw [B.naturality, D.naturality, Category.assoc, Category.assoc]
    equivariant := by
      intro V i g p
      rw [D.equivariant, B.equivariant] }
  exact E.rep.homEquiv.symm ⟨x, fun i p => (B.field _ _).trans (D.field _ _)⟩

lemma eval_pair_comp (i : V ⟶ T) (r : T ⟶ R.X) (s : T ⟶ D.R.X) (p : V ⟶ P.P.X) :
    E.eval (i ≫ B.pair D E r s) p = B.rep (i ≫ r) (D.eval (i ≫ s) p) := by
  rw [E.eval_comp, pair, Equiv.apply_symm_apply]

lemma eval_pair (r : T ⟶ R.X) (s : T ⟶ D.R.X) (p : T ⟶ P.P.X) :
    E.eval (B.pair D E r s) p = B.rep r (D.eval s p) := by
  simpa only [Category.id_comp] using B.eval_pair_comp D E (𝟙 T) r s p

lemma pair_naturality (i : V ⟶ T) (r : T ⟶ R.X) (s : T ⟶ D.R.X) :
    i ≫ B.pair D E r s = B.pair D E (i ≫ r) (i ≫ s) := by
  apply E.ext
  intro W j p
  rw [← Category.assoc, B.eval_pair_comp, B.eval_pair_comp, Category.assoc, Category.assoc]

lemma pair_right (h : T ⟶ H.X) (r : T ⟶ R.X) (s : T ⟶ D.R.X) :
    B.pair D E r (h • s) = h • B.pair D E r s := by
  apply E.ext
  intro V i p
  rw [B.eval_pair_comp, ModObj.comp_smul, ModObj.comp_smul, D.translate, E.translate,
    B.eval_pair_comp]

lemma pair_left (h : T ⟶ H.X) (r : T ⟶ R.X) (s : T ⟶ D.R.X) :
    B.pair D E (h • r) s = h • B.pair D E r s := by
  apply E.ext
  intro V i p
  rw [B.eval_pair_comp, ModObj.comp_smul, ModObj.comp_smul, E.translate, B.eval_pair_comp]
  let t := A.action.act (i ≫ h)⁻¹ p
  obtain ⟨g, eg, _⟩ := P.P.simplyTransitive t p
  have hgt : g • t = A.action.act (i ≫ h) t := by
    rw [eg]
    unfold t
    rw [← A.action.act_mul, mul_inv_cancel, A.action.act_one]
  have e := B.invariant (i ≫ h) g (i ≫ r) t _ (D.field (i ≫ s) t) hgt
  rw [← D.equivariant, eg] at e
  exact e

variable [IsCommMonObj H.X] (C : ContractedProduct R D.R)

/-- Tensoring the translating torsor with the initial frames identifies the
frame torsor of the translated pair. -/
def tensorMap : C.Q ⟶ E.R :=
  (C.existsUnique_hom E.R (B.pair D E) (B.pair_naturality D E) (B.pair_left D E)
    (B.pair_right D E)).exists.choose

lemma lift_tensorMap (r : T ⟶ R.X) (s : T ⟶ D.R.X) :
    lift r s ≫ C.q ≫ (B.tensorMap D E C).iso.hom = B.pair D E r s :=
  (C.existsUnique_hom E.R (B.pair D E) (B.pair_naturality D E) (B.pair_left D E)
    (B.pair_right D E)).exists.choose_spec r s

variable {Q' Y' : QuotientObject G Z} (B' : FrameTranslation A R Q' Y')
  (D' : FrameModel A Q') (E' : FrameModel A Y') (C' : ContractedProduct R D'.R)

/-- The comparison is natural for a map of pairs and a compatible map of twists. -/
lemma tensorMap_naturality (f : Q ⟶ Q') (g : Y ⟶ Y')
    (e : ∀ {T : Over S} (r : T ⟶ R.X) (q : T ⟶ Q.P.X),
      B.rep r q ≫ g.e.iso.hom = B'.rep r (q ≫ f.e.iso.hom)) :
    C.map C' (𝟙 R) (D.map D' f) ≫ B'.tensorMap D' E' C' = B.tensorMap D E C ≫ E.map E' g := by
  apply Hom.ext
  apply Iso.ext
  apply C.hom_ext
  intro T r s
  change lift r s ≫ C.q ≫ (C.map C' (𝟙 R) (D.map D' f)).iso.hom ≫ (B'.tensorMap D' E' C').iso.hom =
    lift r s ≫ C.q ≫ (B.tensorMap D E C).iso.hom ≫ (E.map E' g).iso.hom
  rw [C.lift_map_assoc, B'.lift_tensorMap, ← Category.assoc C.q, ← Category.assoc,
    B.lift_tensorMap]
  change B'.pair D' E' (r ≫ 𝟙 _) (s ≫ (D.map D' f).iso.hom) = _
  rw [Category.comp_id]
  apply E'.ext
  intro V i p
  rw [B'.eval_pair_comp, ← Category.assoc i s, D.eval_map, ← Category.assoc, E.eval_map,
    B.eval_pair_comp, e]

end FrameTranslation

section

variable {A R} [IsCommMonObj H.X] [IsAffineHom H.X.hom]
  {T : Type (u+1)} [Category.{u} T] {r t : T ⥤ QuotientObject G Z}

/-- A natural family of twist representatives. -/
structure NaturalTranslation (A : RegularAction P H) (R : FppfTorsor H)
    (r t : T ⥤ QuotientObject G Z) where
  component : ∀ Q, FrameTranslation A R (r.obj Q) (t.obj Q)
  comm : ∀ {Q Q' : T} (f : Q ⟶ Q') {W : Over S} (b : W ⟶ R.X)
    (q : W ⟶ (r.obj Q).P.X),
    (component Q).rep b q ≫ (t.map f).e.iso.hom = (component Q').rep b (q ≫ (r.map f).e.iso.hom)

/-- Relative frames turn the family of translations into left tensoring. -/
def NaturalTranslation.comparison (B : NaturalTranslation A R r t)
    (M : ∀ Q, FrameModel A Q) :
    (r ⋙ FrameModel.functor M) ⋙ tensorBy R ≅ t ⋙ FrameModel.functor M := by
  refine NatIso.ofComponents (fun Q => asIso ((B.component Q).tensorMap
    (M _) (M _) (tensorTorsors R _))) ?_
  intro Q Q' f
  exact (B.component Q).tensorMap_naturality (M _) (M _) (tensorTorsors R _)
    (B.component Q') (M _) (M _) (tensorTorsors R _) (r.map f) (t.map f) (B.comm f)

end
end Langlands.Ngo.Hitchin.DiscProduct
