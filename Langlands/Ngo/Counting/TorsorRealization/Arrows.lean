import Langlands.Ngo.Counting.TorsorRealization.Families

/-! # Descent of equivariant maps from compatible trivializations -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.PresheafTorsor
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.Ngo.Counting.Realization

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {S : Scheme.{u}} {G : GroupScheme S} {U T V : Over S}
  {X : Over S} [SchemeAction G X] {A B : QuotientObject G X}

/-- An epimorphism suffices for injectivity on sections of a torsor, by
applying the difference map. -/
theorem section_injective (P : Fppf G) (p : V ⟶ T) [Epi p] :
    Function.Injective (P.F.map p.op) := by
  intro x y h
  have e : P.action.diff x y = 1 := by
    apply (cancel_epi p).mp
    rw [← P.action.diff_naturality, h, MonObj.comp_one]
    exact (P.action.eq_diff (P.action.one_act _)).symm
  simpa only [e, P.action.one_act] using P.action.diff_act x y

variable [Flat U.hom] [LocallyOfFinitePresentation U.hom] [Surjective U.hom]

/-- Glue the local map which keeps the coordinate relative to the chosen sections. -/
theorem transport {P Q : Fppf G} (x : P.F.obj (op U)) (y : Q.F.obj (op U))
    (hc : ∀ {V : Over S} (a b : V ⟶ U),
      (P.action.cocycle x).toFun a b = (Q.action.cocycle y).toFun a b) :
    ∃ f : P.F ⟶ Q.F, ∀ {T : Over S} (a : T ⟶ U) (g : T ⟶ G.X),
      f.app _ (P.action.act g (P.F.map a.op x)) = Q.action.act g (Q.F.map a.op y) := by
  have localMap (T : Over S) (z : P.F.obj (op T)) : ∃ w : Q.F.obj (op T),
      ∀ {V : Over S} (t : V ⟶ T) (a : V ⟶ U), Q.F.map t.op w =
        Q.action.act (P.action.diff (P.F.map a.op x) (P.F.map t.op z)) (Q.F.map a.op y) := by
    apply descend U Q.isSheaf
    · intro V W s t a
      simp only [Q.action.naturality, ← P.action.diff_naturality, op_comp,
        Functor.map_comp_apply]
    · intro V t a b
      have h : P.action.diff (P.F.map b.op x) (P.F.map t.op z) =
          P.action.diff (P.F.map a.op x) (P.F.map t.op z) *
          (P.action.cocycle x).toFun a b := by
        symm
        apply P.action.eq_diff
        rw [P.action.mul_act, P.action.cocycle_act, P.action.diff_act]
      rw [h, hc, Q.action.mul_act, Q.action.cocycle_act]
  choose f hf using localMap
  let φ : P.F ⟶ Q.F := {
    app := fun T => ↾(f T.unop)
    naturality := by
      intro T V r
      apply ConcreteCategory.hom_ext
      intro z
      change f V.unop (P.F.map r z) = Q.F.map r (f T.unop z)
      apply ext_local U Q.isSheaf
      intro W s a
      rw [hf _ _ s a, ← Functor.map_comp_apply Q.F]
      have h := hf T.unop z (s ≫ r.unop) a
      rw [op_comp, Functor.map_comp_apply P.F] at h
      exact h.symm }
  refine ⟨φ, ?_⟩
  intro T a g
  have h := hf T (P.action.act g (P.F.map a.op x)) (𝟙 T) a
  rw [op_id, Functor.map_id_apply, Functor.map_id_apply, ← P.action.eq_diff (g := g) rfl] at h
  exact h

/-- An equivariant map carrying `x` to `y` is determined everywhere. -/
theorem hom_ext (x : A.P.F.obj (op U)) {f g : A ⟶ B}
    (h : f.e.hom.app _ x = g.e.hom.app _ x) : f = g := by
  apply QuotientObject.Hom.ext
  apply Iso.ext
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro z
  apply ext_local U B.P.isSheaf
  intro V t a
  rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
  let d := A.P.action.diff (A.P.F.map a.op x) (A.P.F.map t.op z)
  have hd : A.P.action.act d (A.P.F.map a.op x) = A.P.F.map t.op z := A.P.action.diff_act _ _
  rw [← hd, f.equivariant, g.equivariant, NatTrans.naturality_apply,
    NatTrans.naturality_apply, h]

/-- Equal local images and equal transition functions give a quotient arrow. -/
theorem arrow_of_sections (x : A.P.F.obj (op U)) (y : B.P.F.obj (op U))
    (hm : (A.a.app _ x).down = (B.a.app _ y).down)
    (hc : ∀ {V : Over S} (a b : V ⟶ U),
      (A.P.action.cocycle x).toFun a b = (B.P.action.cocycle y).toFun a b) :
    ∃ f : A ⟶ B, f.e.hom.app _ x = y := by
  obtain ⟨f, hf⟩ := transport (P := A.P) (Q := B.P) x y hc
  obtain ⟨g, hg⟩ := transport (P := B.P) (Q := A.P) y x (fun a b => (hc a b).symm)
  have fx : f.app _ x = y := by
    simpa only [op_id, Functor.map_id_apply, A.P.action.one_act, B.P.action.one_act] using
      hf (𝟙 U) 1
  have equiv {T : Over S} (h : T ⟶ G.X) (z : A.P.F.obj (op T)) :
      f.app _ (A.P.action.act h z) = B.P.action.act h (f.app _ z) := by
    apply ext_local U B.P.isSheaf
    intro V t a
    rw [← NatTrans.naturality_apply, A.P.action.naturality, B.P.action.naturality,
      ← NatTrans.naturality_apply]
    have hd := A.P.action.diff_act (A.P.F.map a.op x) (A.P.F.map t.op z)
    generalize A.P.action.diff _ _ = d at hd
    rw [← hd, ← A.P.action.mul_act, hf, hf, B.P.action.mul_act]
  refine ⟨⟨⟨f, g, ?_, ?_⟩, equiv, ?_⟩, fx⟩
  · apply NatTrans.ext
    funext T
    apply ConcreteCategory.hom_ext
    intro z
    change g.app _ (f.app _ z) = z
    apply ext_local U A.P.isSheaf
    intro V t a
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    have hd := A.P.action.diff_act (A.P.F.map a.op x) (A.P.F.map t.op z)
    generalize A.P.action.diff _ _ = d at hd
    rw [← hd, hf, hg]
  · apply NatTrans.ext
    funext T
    apply ConcreteCategory.hom_ext
    intro z
    change f.app _ (g.app _ z) = z
    apply ext_local U B.P.isSheaf
    intro V t a
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    have hd := B.P.action.diff_act (B.P.F.map a.op y) (B.P.F.map t.op z)
    generalize B.P.action.diff _ _ = d at hd
    rw [← hd, hg, hf]
  · apply NatTrans.ext
    funext T
    apply ConcreteCategory.hom_ext
    intro z
    change B.a.app _ (f.app _ z) = A.a.app _ z
    apply ext_local (F := (schemeYoneda S).obj X) U ((schemeSheaf S).obj X).property
    intro V t a
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    have hd := A.P.action.diff_act (A.P.F.map a.op x) (A.P.F.map t.op z)
    generalize A.P.action.diff _ _ = d at hd
    rw [← hd, hf]
    apply ULift.ext
    rw [B.equivariant, A.equivariant, NatTrans.naturality_apply, NatTrans.naturality_apply,
      show A.a.app _ x = B.a.app _ y from ULift.ext hm]

end Langlands.Ngo.Counting.Realization
