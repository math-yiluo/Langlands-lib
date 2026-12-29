import Langlands.Ngo.Counting.TwistedPoint
import Langlands.Endoscopy.Weighted.CyclicTwists
import Langlands.Endoscopy.Weighted.MeasuredOrbits
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.PUnit
import Mathlib.CategoryTheory.Products.Basic

/-! # Products of twisted action groupoids -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.ProductTwists
open _root_.CategoryTheory Langlands.Ngo.Counting
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

variable {P M Q N : Type*} [Group P] [MulAction P M] [Group Q] [MulAction Q N]

/-- Let the two groups act on their respective coordinates. -/
@[instance_reducible] def action : MulAction (P × Q) (M × N) where
  smul g x := (g.1 • x.1, g.2 • x.2)
  one_smul _ := Prod.ext (one_smul P _) (one_smul Q _)
  mul_smul g h _ := Prod.ext (mul_smul g.1 h.1 _) (mul_smul g.2 h.2 _)

attribute [local instance] action
variable {σ : P ≃* P} {τ : M ≃ M} {s : Q ≃* Q} {v : N ≃ N}
  (a : ∀ p x, τ (p • x) = σ p • τ x) (b : ∀ g y, v (g • y) = s g • v y)

include a b in
theorem compatible (g : P × Q) (z : M × N) :
    (τ.prodCongr v) (g • z) = (σ.prodCongr s) g • (τ.prodCongr v) z :=
  Prod.ext (a _ _) (b _ _)

local notation "T₁" => TwistedGroupoid σ τ a
local notation "T₂" => TwistedGroupoid s v b
local notation "T" => TwistedGroupoid (σ.prodCongr s) (τ.prodCongr v) (compatible a b)

/-- Pair the points and pair their twists. -/
def pair (x : TwistedPoint σ τ a) (y : TwistedPoint s v b) :
    TwistedPoint (σ.prodCongr s) (τ.prodCongr v) (compatible a b) :=
  ⟨(x.point,y.point), (x.twist,y.twist), Prod.ext x.fixed y.fixed⟩

private theorem pair_smul (x : TwistedPoint σ τ a) (y : TwistedPoint s v b) (g : P × Q) :
    g • pair a b x y = pair a b (g.1 • x) (g.2 • y) := rfl

private theorem pair_eq {x x' : TwistedPoint σ τ a} {y y' : TwistedPoint s v b}
    (h : pair a b x y = pair a b x' y') : x = x' ∧ y = y' := by
  have hp := congrArg TwistedPoint.point h
  have ht := congrArg TwistedPoint.twist h
  exact ⟨TwistedPoint.ext (congrArg Prod.fst hp) (congrArg Prod.fst ht),
    TwistedPoint.ext (congrArg Prod.snd hp) (congrArg Prod.snd ht)⟩

/-- The pairing on groupoids. -/
def functor : (T₁) × (T₂) ⥤ T where
  obj z := ActionCategory.objEquiv (P × Q) _ (pair a b z.1.back z.2.back)
  map {x y} f := ⟨(f.1.hom,f.2.hom), by
    have hx : (f.1.hom : P) • x.1.back = y.1.back := f.1.map_val
    have hy : (f.2.hom : Q) • x.2.back = y.2.back := f.2.map_val
    exact congrArg₂ (pair a b) hx hy⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem faithful : (functor a b).Faithful where
  map_injective {x y} f g he := by
    have hg : (f.1.hom,f.2.hom) = (g.1.hom,g.2.hom) := congrArg (fun u => u.hom) he
    exact Prod.ext (Functor.Elements.hom_ext (congrArg Prod.fst hg))
      (Functor.Elements.hom_ext (congrArg Prod.snd hg))

private theorem full : (functor a b).Full := by
  constructor
  intro x y f
  have hf : (f.hom : P × Q) • pair a b x.1.back x.2.back = pair a b y.1.back y.2.back := f.map_val
  rw [pair_smul] at hf
  obtain ⟨hx,hy⟩ := pair_eq a b hf
  exact ⟨(⟨f.hom.1,hx⟩,⟨f.hom.2,hy⟩),Functor.Elements.hom_ext rfl⟩

private theorem ess : (functor a b).EssSurj := by
  constructor
  intro z
  let x : TwistedPoint σ τ a := ⟨z.back.point.1,z.back.twist.1,congrArg Prod.fst z.back.fixed⟩
  let y : TwistedPoint s v b := ⟨z.back.point.2,z.back.twist.2,congrArg Prod.snd z.back.fixed⟩
  exact ⟨(ActionCategory.objEquiv P _ x, ActionCategory.objEquiv Q _ y), ⟨eqToIso rfl⟩⟩

/-- The twisted groupoid for a product is the product of the twisted groupoids. -/
def equivalence : (T₁) × (T₂) ≌ T := by
  have : (functor a b).IsEquivalence := ⟨faithful a b, full a b, ess a b⟩
  exact (functor a b).asEquivalence

theorem equivalence_obj (x : T₁) (y : T₂) :
    ((equivalence a b).functor.obj (x,y)).back = pair a b x.back y.back := rfl

theorem equivalence_map {x y : (T₁) × (T₂)} (f : x ⟶ y) :
    ((equivalence a b).functor.map f).hom = (f.1.hom,f.2.hom) := rfl

end Langlands.Endoscopy.Weighted.ProductTwists

namespace Langlands.Endoscopy.Weighted.HeightBlock.ChamberCells
open _root_.CategoryTheory Langlands.Ngo.Counting MeasureTheory GMFamily
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option maxRecDepth 15000
universe u v w x y t r t' r'
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {V : Submodule ℝ E} {R : Finset E} {B : HeightBlock.{u,v,w} V} (A : B.ChamberCells R)

/-- An action with Frobenius and measured representatives whose twisting
element depends only on the class of the cell. -/
structure TwistedOrbits (d : ℂ) where
  P : Type t
  M : Type r
  [group : Group P]
  [action : MulAction P M]
  σ : P ≃* P
  τ : M ≃ M
  compatible : ∀ g x, τ (g • x) = σ g • τ x
  orbits : A.MeasuredOrbits (TwistedGroupoid σ τ compatible) d
  twist : B.C → P
  index : ∀ z, (orbits.rep z).back.twist = twist z.1

namespace TwistedOrbits
attribute [instance] group action
variable {A} {d : ℂ} (W : A.TwistedOrbits.{u,v,w,t,r} d)

/-- Transport over the geometric factors of a single closed place. -/
def cycle (n : ℕ) : A.TwistedOrbits.{u,v,w,t,r} d where
  P := Fin (n+1) → W.P
  M := Fin (n+1) → W.M
  σ := CyclicTwists.groupShift n W.σ
  τ := CyclicTwists.shift n W.τ
  compatible := CyclicTwists.compatible n W.σ W.τ W.compatible
  orbits := W.orbits.map (CyclicTwists.equivalence n W.σ W.τ W.compatible)
  twist c := Fin.cases (motive := fun _ : Fin (n+1) => W.P) (W.twist c) (fun _ => 1)
  index z := by
    change (Fin.cases (motive := fun _ : Fin (n+1) => W.P) (W.orbits.rep z).back.twist
      (fun _ => 1)) = _
    rw [W.index]

def restrict {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] {a' : Submodule ℝ E'} {R' : Finset E'}
    (L : ChamberRestriction R' a' R V) (m : ℝ) : (A.restrict L m).TwistedOrbits d :=
  { W with orbits := W.orbits.restrict L m }

def based (Q : parabolics R V) : (A.based Q).TwistedOrbits d :=
  { W with orbits := W.orbits.based Q }

/-- Combine two places with their prescribed class twists. -/
def product {B' : HeightBlock.{u,x,y} V} {A' : B'.ChamberCells R} {d' : ℂ}
    (W' : A'.TwistedOrbits.{u,x,y,t',r'} d') (hs : ∀ c, SFinite (B'.ν c)) :
    (A.product A' hs).TwistedOrbits.{u,max v x,max w y,max t t',max r r'} (d * d') where
  P := W.P × W'.P
  M := W.M × W'.M
  action := ProductTwists.action
  σ := W.σ.prodCongr W'.σ
  τ := W.τ.prodCongr W'.τ
  compatible := ProductTwists.compatible W.compatible W'.compatible
  orbits := (W.orbits.product W'.orbits hs).map (ProductTwists.equivalence W.compatible W'.compatible)
  twist c := (W.twist c.1, W'.twist c.2)
  index z := Prod.ext (W.index ⟨z.1.1,z.2.1⟩) (W'.index ⟨z.1.2,z.2.2⟩)

private theorem trivialCompatibility (g x : PUnit.{1}) :
    Equiv.refl _ (g • x) = MulEquiv.refl _ g • Equiv.refl _ x := rfl

/-- The empty product, with one object and the trivial group. -/
def point (V : Submodule ℝ E) (R : Finset E) :
    (ChamberCells.point.{u,v,w} V R 1).TwistedOrbits 1 := by
  let C := TwistedGroupoid (MulEquiv.refl PUnit.{1}) (Equiv.refl PUnit.{1}) trivialCompatibility
  let r : C := ActionCategory.objEquiv _ _ ⟨PUnit.unit,1,rfl⟩
  have unique (x y : C) : x = y := by
    apply (ActionCategory.objEquiv _ _).symm.injective
    exact TwistedPoint.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  have hc : Nat.card (r ⟶ r) = 1 := by
    have : Subsingleton (r ⟶ r) := ⟨fun f g => Functor.Elements.hom_ext
      (Subsingleton.elim (α := PUnit.{1}) f.hom g.hom)⟩
    exact Nat.card_eq_one_iff_unique.mpr ⟨this,⟨𝟙 _⟩⟩
  refine { P := PUnit.{1}, M := PUnit.{1}, σ := MulEquiv.refl _, τ := Equiv.refl _
           compatible := trivialCompatibility, orbits := ?_, twist := fun _ => 1, index := ?_ }
  · refine ⟨⟨fun _ => r, fun y => ⟨⟨PUnit.unit,PUnit.unit⟩,⟨eqToHom (unique y r)⟩⟩,
      ?_,fun _ => hc.symm ▸ Nat.one_pos⟩,?_⟩
    · rintro ⟨⟨⟩,⟨⟩⟩ ⟨⟨⟩,⟨⟩⟩ _
      rfl
    · intro z
      change (1 : ℂ) / Nat.card (r ⟶ r) * 1 = _
      rw [hc]
      simp [mass, ChamberCells.point, HeightBlock.point, measureReal_def]
  · intro z
    exact Subsingleton.elim _ _

end TwistedOrbits
end Langlands.Endoscopy.Weighted.HeightBlock.ChamberCells
