import Langlands.AlgebraicGeometry.Stacks.Proper
import Langlands.CategoryTheory.Sites.PseudofunctorPointFiberAtlasRestriction

/-! # Common refinements of representatives of stack points -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.Pseudofunctor.CoGrothendieck
open Langlands.CategoryTheory

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Langlands.AlgebraicGeometry.Stacks.PointGeometry

variable {S : Scheme.{u}} {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1}}
  {U V T : Over S}

abbrev Obj (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1}) (U : Over S) :=
  F.obj (.mk (op U))

abbrev pull (a : V ⟶ U) (ξ : Obj F U) := (F.map a.op.toLoc).toFunctor.obj ξ

abbrev act (α : Pseudofunctor.StrongTrans F G) (ξ : Obj F U) :=
  (α.app (.mk (op U))).toFunctor.obj ξ

abbrev pt (ξ : Obj F U) := pointOf (F := F) ⟨U, ξ⟩

def cmp (a : V ⟶ U) (b : T ⟶ V) (ξ : Obj F U) : pull (b ≫ a) ξ ≅ pull b (pull a ξ) :=
  PseudofunctorPointFiberAtlasRestriction.atlasComparison F a ξ b

def natIso (α : Pseudofunctor.StrongTrans F G) (a : V ⟶ U) (ξ : Obj F U) :
    act α (pull a ξ) ≅ pull a (act α ξ) := (Cat.Hom.toNatIso (α.naturality a.op.toLoc)).app ξ

lemma pt_eq {ξ : Obj F U} {η : Obj F V} (a : T ⟶ U) (b : T ⟶ V)
    (e : pull a ξ ≅ pull b η) (t : T.left) : pt ξ (a.left t) = pt η (b.left t) :=
  (pointOf_pullback a ξ t).symm.trans ((pointOf_iso e t).trans (pointOf_pullback b η t))

def Common (p q : MarkedPoint F) : Prop :=
  ∃ (W : Over S) (a : W ⟶ p.1.base) (b : W ⟶ q.1.base) (w : W.left),
    a.left w = p.2 ∧ b.left w = q.2 ∧ Nonempty (pull a p.1.fiber ≅ pull b q.1.fiber)

lemma Common.trans {p q r : MarkedPoint F} (h : Common p q) (k : Common q r) : Common p r := by
  obtain ⟨W, a, b, w, ha, hb, ⟨e⟩⟩ := h
  obtain ⟨Z, c, d, z, hc, hd, ⟨i⟩⟩ := k
  let l := pullback.fst b c
  let m := pullback.snd b c
  have hpb := (IsPullback.of_hasPullback b c).map (Over.forget S)
  obtain ⟨t, ht, ht'⟩ := Scheme.exists_preimage_of_isPullback hpb w z (hb.trans hc.symm)
  change l.left t = w at ht
  change m.left t = z at ht'
  refine ⟨_, l ≫ a, m ≫ d, t, ?_, ?_, ⟨?_⟩⟩
  · simpa only [Over.comp_left, Scheme.Hom.comp_apply, ht] using ha
  · simpa only [Over.comp_left, Scheme.Hom.comp_apply, ht'] using hd
  · exact PseudofunctorPointFiber.pullIso e l (l ≫ a) (l ≫ b) rfl rfl ≪≫
      PseudofunctorPointFiber.pullIso i m (l ≫ b) (m ≫ d) pullback.condition.symm rfl

lemma common_of_eq [∀ A, IsGroupoid (Obj F A)] {p q : MarkedPoint F}
    (h : pointOf p.1 p.2 = pointOf q.1 q.2) : Common p q := by
  have k : Relation.EqvGen (PointRelation F) p q := Quot.eqvGen_exact h
  clear h
  induction k with
  | rel x y r =>
    cases r with
    | @ofHom X Y f x =>
      exact ⟨X.base, 𝟙 _, f.base, x, rfl, rfl,
        ⟨(Cat.Hom.toNatIso (F.mapId (.mk (op X.base)))).app X.fiber ≪≫ asIso f.fiber⟩⟩
  | refl p => exact ⟨_, 𝟙 _, 𝟙 _, p.2, rfl, rfl, ⟨Iso.refl _⟩⟩
  | symm _ _ _ ih =>
    obtain ⟨W, a, b, w, ha, hb, ⟨e⟩⟩ := ih
    exact ⟨W, b, a, w, hb, ha, ⟨e.symm⟩⟩
  | trans _ _ _ _ _ i j => exact i.trans j

lemma refine_eq [∀ A, IsGroupoid (Obj F A)] {ξ : Obj F U} {η : Obj F V}
    {x : U.left} {y : V.left} (h : pt ξ x = pt η y) :
    ∃ (W : Over S) (a : W ⟶ U) (b : W ⟶ V) (w : W.left),
      a.left w = x ∧ b.left w = y ∧ Nonempty (pull a ξ ≅ pull b η) :=
  common_of_eq (p := ⟨⟨U, ξ⟩, x⟩) (q := ⟨⟨V, η⟩, y⟩) h

end Langlands.AlgebraicGeometry.Stacks.PointGeometry
