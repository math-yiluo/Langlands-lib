import Langlands.AlgebraicGeometry.SmoothLifting.FlatBaseChange
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.Tactic.Abel

/-! # Affine combinations of maps over a scheme -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.AlgebraicGeometry.SmoothLifting

namespace Langlands.Ngo.Hitchin.ReductionLifting

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- An affine test object over a scheme, with a specified square-zero ideal. -/
structure Test (S : Scheme.{u}) where
  A : CommRingCat.{u}
  s : Spec A ⟶ S
  I : Ideal A
  sq : SqZero I

namespace Test

variable {S : Scheme.{u}} (T : Test S) {X Y : Over S}

abbrev obj : Over S := Over.mk T.s
abbrev red := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk T.I))
abbrev closed : Over S := Over.mk (T.red ≫ T.s)
abbrev j : T.closed ⟶ T.obj := Over.homMk T.red rfl

def Same (x y : T.obj ⟶ X) : Prop := T.j ≫ x = T.j ≫ y

lemma same_iff (x y : T.obj ⟶ X) : T.Same x y ↔ T.red ≫ x.left = T.red ≫ y.left :=
  ⟨fun h => congrArg (fun f => f.left) h, fun h => Over.OverMorphism.ext h⟩

abbrev Lifts (e : T.obj ⟶ X) := GLift X.hom T.I (T.red ≫ e.left) T.s

def pack (e x : T.obj ⟶ X) (hx : T.Same x e) : T.Lifts e :=
  ⟨x.left, (T.same_iff x e).mp hx, Over.w x⟩

abbrev origin (e : T.obj ⟶ X) := T.pack e e rfl
abbrev M (e : T.obj ⟶ X) := LiftModule T.sq (T.origin e)

def point {e : T.obj ⟶ X} (x : T.M e) : T.obj ⟶ X := Over.homMk x.1 x.2.2

lemma same_point {e : T.obj ⟶ X} (x : T.M e) : T.Same (T.point x) e :=
  (T.same_iff _ _).mpr x.2.1

lemma point_injective (e : T.obj ⟶ X) : Function.Injective (T.point (e := e)) :=
  fun _ _ h => Subtype.ext (congrArg (fun f => f.left) h)

lemma point_zero (e : T.obj ⟶ X) : T.point (0 : T.M e) = e := rfl

/-- The equation `z = e + a (x-e) + b (y-e)` on lifts of a common reduction. -/
structure Comb (a b : T.A) (e x y z : T.obj ⟶ X) : Prop where
  hx : T.Same x e
  hy : T.Same y e
  eqn : (LiftModule.lin T.sq (T.origin e) (T.pack e x hx) (T.pack e y hy) a b).1 = z.left

variable {T} {a b : T.A} {e x y z : T.obj ⟶ X}

lemma Comb.same (h : T.Comb a b e x y z) : T.Same z e := by
  rw [same_iff, ← h.eqn]
  exact (LiftModule.lin T.sq (T.origin e) (T.pack e x h.hx) (T.pack e y h.hy) a b).2.1

lemma Comb.const (a b : T.A) (e : T.obj ⟶ X) : T.Comb a b e e e e :=
  ⟨rfl, rfl, congrArg Subtype.val (LiftModule.lin_self T.sq (T.origin e) a b)⟩

lemma Comb.post (h : T.Comb a b e x y z) (f : X ⟶ Y) :
    T.Comb a b (e ≫ f) (x ≫ f) (y ≫ f) (z ≫ f) := by
  have hi {w : T.obj ⟶ X} (hw : T.Same w e) : T.Same (w ≫ f) (e ≫ f) := by
    unfold Same at *
    rw [← Category.assoc, hw, Category.assoc]
  refine ⟨hi h.hx, hi h.hy, ?_⟩
  have hx : (T.red ≫ e.left) ≫ f.left = T.red ≫ (e ≫ f).left := Category.assoc _ _ _
  exact (LiftModule.lin_map f.left (Over.w f) hx T.sq (T.origin e) (T.origin (e ≫ f))
    rfl (T.pack e x h.hx) (T.pack e y h.hy) a b).symm.trans
      (congrArg (· ≫ f.left) h.eqn)

lemma Comb.pair {e' x' y' z' : T.obj ⟶ Y} (h : T.Comb a b e x y z)
    (h' : T.Comb a b e' x' y' z') :
    T.Comb a b (lift e e') (lift x x') (lift y y') (lift z z') := by
  have hi {w : T.obj ⟶ X} {w' : T.obj ⟶ Y} (hw : T.Same w e) (hw' : T.Same w' e') :
      T.Same (lift w w') (lift e e') := by
    unfold Same at *
    rw [comp_lift, comp_lift, hw, hw']
  have hx := hi h.hx h'.hx
  have hy := hi h.hy h'.hy
  let r : T.M (lift e e') := LiftModule.lin T.sq (T.origin (lift e e'))
    (T.pack _ _ hx) (T.pack _ _ hy) a b
  have hr : T.Comb a b (lift e e') (lift x x') (lift y y') (T.point r) := ⟨hx, hy, rfl⟩
  refine ⟨hx, hy, congrArg (fun f => f.left) (show T.point r = lift z z' from ?_)⟩
  apply CartesianMonoidalCategory.hom_ext
  · have hf := hr.post (fst _ _)
    rw [lift_fst, lift_fst, lift_fst] at hf
    rw [lift_fst]
    exact Over.OverMorphism.ext (hf.eqn.symm.trans h.eqn)
  · have hf := hr.post (snd _ _)
    rw [lift_snd, lift_snd, lift_snd] at hf
    rw [lift_snd]
    exact Over.OverMorphism.ext (hf.eqn.symm.trans h'.eqn)

/-- A morphism of test schemes carrying the closed subscheme into the closed subscheme. -/
def Compatible {U : Test S} (f : U.obj ⟶ T.obj) : Prop :=
  ∃ f₀ : U.closed ⟶ T.closed, U.j ≫ f = f₀ ≫ T.j

lemma Same.pre {U : Test S} (h : T.Same x e) (f : U.obj ⟶ T.obj) (hf : Compatible f) :
    U.Same (f ≫ x) (f ≫ e) := by
  obtain ⟨f₀, hf₀⟩ := hf
  unfold Same at *
  rw [← Category.assoc, hf₀, Category.assoc, h, ← Category.assoc, ← hf₀, Category.assoc]

lemma Comb.pre {U : Test S} (h : T.Comb a b e x y z) (f : U.obj ⟶ T.obj)
    (hf : Compatible (T := T) (U := U) f) (ρ : T.A ⟶ U.A) (hρ : Spec.map ρ = f.left) :
    U.Comb (ρ.hom a) (ρ.hom b) (f ≫ e) (f ≫ x) (f ≫ y) (f ≫ z) := by
  have hx := h.hx.pre f hf
  have hy := h.hy.pre f hf
  refine ⟨hx, hy, ?_⟩
  let : Algebra T.A U.A := ρ.hom.toAlgebra
  have he : restrC U.A e.left = (f ≫ e).left := congrArg (· ≫ e.left) hρ
  let r := GLift.res U.A (T.origin e)
  let p := GLift.res U.A (T.pack e x h.hx)
  let q := GLift.res U.A (T.pack e y h.hy)
  have hr : IsGlobalLift X.hom U.I (U.red ≫ (f ≫ e).left) U.s r.1 := by
    rw [show r.1 = (f ≫ e).left from he]; exact (U.origin (f ≫ e)).2
  have hp : p.1 = (f ≫ x).left := congrArg (· ≫ x.left) hρ
  have hq : q.1 = (f ≫ y).left := congrArg (· ≫ y.left) hρ
  have hpq : ∀ i : Fin 2, IsGlobalLift X.hom U.I (U.red ≫ (f ≫ e).left) U.s
      (![p.1, q.1] i) := by
    rw [hp, hq]
    intro i
    fin_cases i
    · exact (U.pack _ _ hx).2
    · exact (U.pack _ _ hy).2
  have hr' := congrArg Subtype.val (LiftModule.res_lin U.A T.sq (T.origin e)
    (T.pack e x h.hx) (T.pack e y h.hy) a b)
  refine Eq.trans ?_ (hr'.symm.trans ?_)
  · change gcomb U.sq _ _ _ = gcomb _ r.2 (y := ![p.1,q.1]) _ _
    rw [gcomb_data_indep _ U.sq _ hr _ hpq]
    refine (gcomb_congr U.sq _ _ he _ _ ?_ _).symm
    funext i
    fin_cases i
    · exact hp
    · exact hq
  · change Spec.map ρ ≫ (LiftModule.lin _ _ _ _ _ _).1 = f.left ≫ z.left
    rw [hρ, h.eqn]

/-- The combination law in coordinates based at a possibly different lift. -/
lemma point_comb {w : T.obj ⟶ X} (r p q : T.M w) (a b : T.A) :
    T.Comb a b (T.point r) (T.point p) (T.point q)
      (T.point (r + (a • (p - r) + b • (q - r)))) := by
  have hp : T.Same (T.point p) (T.point r) :=
    (show T.j ≫ T.point p = T.j ≫ w from T.same_point p).trans
      (show T.j ≫ T.point r = T.j ≫ w from T.same_point r).symm
  have hq : T.Same (T.point q) (T.point r) :=
    (show T.j ≫ T.point q = T.j ≫ w from T.same_point q).trans
      (show T.j ≫ T.point r = T.j ≫ w from T.same_point r).symm
  refine ⟨hp, hq, ?_⟩
  have hc : (LiftModule.lin T.sq (e := r) p q a b : T.M w) =
      r + (a • (p - r) + b • (q - r)) := by
    apply LiftModule.coord_injective T.sq (T.origin w)
    change LiftModule.coord' _ _ (LiftModule.lin _ _ _ _ _ _) = LiftModule.coord' _ _ _
    simp only [LiftModule.coord'_add, LiftModule.coord'_smul, LiftModule.coord'_sub]
    funext i t
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    simp only [LiftModule.coord', LiftModule.coord, LiftModule.grep_lin, Algebra.smul_def]
    ring
  have hg := congrArg Subtype.val hc
  refine Eq.trans ?_ hg
  change gcomb _ _ _ _ = gcomb _ _ _ _
  exact gcomb_data_indep _ _ _ _ _ _ _

lemma Comb.unique {z' : T.obj ⟶ X} (h : T.Comb a b e x y z) (h' : T.Comb a b e x y z') :
    z = z' := Over.OverMorphism.ext (h.eqn.symm.trans h'.eqn)

end Test
end Langlands.Ngo.Hitchin.ReductionLifting
