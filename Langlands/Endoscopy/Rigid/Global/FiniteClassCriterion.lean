import Langlands.Endoscopy.Rigid.Global.GeometricClassDescent

/-! # A finite splitting field presentation of the degree-one cokernel

For a splitting field at a given level, invariant points are described by
maps to its idèles. Their classes in the cokernel vanish precisely when the
corresponding idèle-class maps extend equivariantly to the permutation lattice.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.LevelFirst

open Galois Resolution GeometricAdeles Langlands.Global
open Langlands.Global.AdelicFunctoriality Langlands.ClassFieldTheory.Global

universe u v w

section Functions

variable {G : Type u} [Group G] {L : Type v} [AddCommGroup L] {D : Type w} [CommGroup D]

/-- Equivariant homomorphisms written as a subgroup of the product of the
coefficient groups, for the pointwise topology. -/
def equivMaps (A : G →* Module.End ℤ L) (B : G → D →* D) : Subgroup (L → D) where
  carrier := {p | p 0 = 1 ∧ (∀ x y, p (x + y) = p x * p y) ∧
    ∀ g x, p (A g x) = B g (p x)}
  one_mem' := ⟨rfl, fun _ _ => (one_mul _).symm, fun g _ => (map_one (B g)).symm⟩
  mul_mem' := by
    rintro p q ⟨hp, ep, fp⟩ ⟨hq, eq, fq⟩
    refine ⟨by rw [Pi.mul_apply, hp, hq, one_mul], fun x y => ?_, fun g x => ?_⟩
    · rw [Pi.mul_apply, ep, eq, Pi.mul_apply, Pi.mul_apply, mul_mul_mul_comm]
    · rw [Pi.mul_apply, fp, fq, Pi.mul_apply, map_mul]
  inv_mem' := by
    rintro p ⟨hp, ep, fp⟩
    simp only [Set.mem_ofPred_eq, Pi.inv_apply, hp, inv_one, ep, fp, mul_inv, map_inv,
      implies_true, and_self]

variable {A : G →* Module.End ℤ L} {B : G → D →* D}

theorem equivMaps.zero (p : equivMaps A B) : p.val 0 = 1 := p.property.1
theorem equivMaps.add (p : equivMaps A B) (x y : L) : p.val (x + y) = p.val x * p.val y :=
  p.property.2.1 x y
theorem equivMaps.act (p : equivMaps A B) (g : G) (x : L) : p.val (A g x) = B g (p.val x) :=
  p.property.2.2 g x

/-- Forget equivariance. -/
def equivMaps.hom (p : equivMaps A B) : Multiplicative L →* D where
  toFun x := p.val x.toAdd
  map_one' := equivMaps.zero p
  map_mul' x y := equivMaps.add p x.toAdd y.toAdd

end Functions

variable {F : Type u} [Field F] [NumberField F]
  (ι : PlaceEmbeddings F (AlgebraicClosure F)) (i : Index F)
  (E : IntermediateField F (AlgebraicClosure F)) [NumberField E] [IsGalois F E]

local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "Ā" => GeometricAdeles F

/-- Absolute Galois action on idèles via restriction to the finite field extension. -/
def ideleAction (g : Γ) : Ideles E →* Ideles E :=
  (ideleEquiv (g.restrictNormal E).toRingEquiv).toMulEquiv.toMonoidHom

/-- Absolute Galois action on idèle classes via restriction. -/
def classAction (g : Γ) : IdeleClasses E →* IdeleClasses E :=
  (relativeIdeleClassAut F E (g.restrictNormal E)).toMonoidHom

theorem upIdele_action (g : Γ) (x : Ideles E) :
    upIdele E (ideleAction E g x) = actUnits g (upIdele E x) :=
  upIdele_equivariant E g (g.restrictNormal E) (fun y => AlgEquiv.restrictNormal_commutes g E y) x

theorem upClass_action (g : Γ) (x : IdeleClasses E) :
    upClass E (classAction E g x) = actCl g (upClass E x) := upClass_equivariant E g x

/-- Idèle-valued equivariant maps on the relations. -/
abbrev relationIdeles := equivMaps (actX ι i) (ideleAction E)

/-- Idèle-class valued equivariant maps on the permutation lattice. -/
abbrev permClasses := equivMaps (D := IdeleClasses E) (actY ι i) (classAction E)

/-- Extend the idèles in an equivariant map to geometric units. -/
def realizeU : relationIdeles ι i E →* fixedU ι i where
  toFun p := ⟨(upIdele E).comp (equivMaps.hom p), by
    intro g
    apply Points.ext
    intro x
    change actUnits g (upIdele E (p.val (actX ι i g⁻¹ x))) = upIdele E (p.val x)
    rw [← upIdele_action, ← equivMaps.act, ← Module.End.mul_apply, ← map_mul,
      mul_inv_cancel, map_one, Module.End.one_apply]⟩
  map_one' := Subtype.ext (Points.ext fun _ => map_one (upIdele E))
  map_mul' p q := Subtype.ext (Points.ext fun x => map_mul (upIdele E) (p.val x) (q.val x))

theorem realizeU_eval (p : relationIdeles ι i E) (x : X ι i) :
    (realizeU ι i E p).val.eval x = upIdele E (p.val x) := rfl

/-- The cokernel class of an idèle-valued map on the relations. -/
def ideleC : relationIdeles ι i E →* Coker ι i := (fixedC ι i).comp (realizeU ι i E)

variable {ι i E} {j : Index F}

theorem fixedU_eval_action (u : fixedU ι i) (g : Γ) (x : X ι i) :
    u.val.eval (actX ι i g x) = actUnits g (u.val.eval x) := by
  have e := congrArg (fun p : AdelicU ι i => p.eval (actX ι i g x)) (u.property g)
  rw [smul_U_eval, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
    Module.End.one_apply] at e
  exact e.symm

theorem realizeU_surjective (ι : PlaceEmbeddings F (AlgebraicClosure F))
    (hE : E.fixingSubgroup ≤ i.level.subgroup) : Function.Surjective (realizeU ι i E) := by
  intro u
  have hl (x : X ι i) : ∃ y, upIdele E y = u.val.eval x := by
    apply exists_upIdele
    intro g hg
    rw [← fixedU_eval_action, actX_of_mem ι i (hE hg), Module.End.one_apply]
  choose p hp using hl
  refine ⟨⟨p, ?_, ?_, ?_⟩, Subtype.ext (Points.ext hp)⟩
  · apply upIdele_injective E
    rw [hp, map_one, Points.eval_zero]
  · intro x y
    apply upIdele_injective E
    rw [map_mul, hp, hp, hp, Points.eval_add]
  · intro g x
    apply upIdele_injective E
    rw [upIdele_action, hp, hp, fixedU_eval_action]

theorem ideleC_surjective (ι : PlaceEmbeddings F (AlgebraicClosure F))
    (hE : E.fixingSubgroup ≤ i.level.subgroup) : Function.Surjective (ideleC ι i E) :=
  (fixedC_surjective ι i).comp (realizeU_surjective ι hE)

theorem ideleC_eq_one_iff (hE : E.fixingSubgroup ≤ i.level.subgroup)
    (p : relationIdeles ι i E) : ideleC ι i E p = 1 ↔
    ∃ f : permClasses ι i E, ∀ x : X ι i, f.val x.val = ideleClassMap E (p.val x) := by
  rw [ideleC, MonoidHom.comp_apply, fixedC_eq_one_iff_extension]
  constructor
  · rintro ⟨f, he, hx⟩
    have hl (y : Y ι i) : ∃ a, upClass E a = f (.ofAdd y) := by
      apply exists_upClass
      intro g hg
      rw [← he, actY_of_mem ι i (hE hg), Module.End.one_apply]
    choose t ht using hl
    refine ⟨⟨t, ?_, ?_, ?_⟩, fun x => upClass_injective E ((ht _).trans (hx x))⟩
    · apply upClass_injective E
      rw [ht, map_one]
      exact map_one f
    · intro x y
      apply upClass_injective E
      rw [map_mul, ht, ht, ht]
      exact map_mul f (.ofAdd x) (.ofAdd y)
    · intro g y
      apply upClass_injective E
      rw [upClass_action, ht, ht, he]
  · rintro ⟨f, hf⟩
    refine ⟨(upClass E).comp (equivMaps.hom (D := IdeleClasses E) f), fun g y => ?_, fun x => ?_⟩
    · change upClass E (f.val (actY ι i g y)) = actCl g (upClass E (f.val y))
      rw [equivMaps.act, upClass_action]
    · exact congrArg (upClass E) (hf x)

/-- Precomposition on the idèles of a common splitting field. -/
def restrictIdeles (ι : PlaceEmbeddings F (AlgebraicClosure F))
    (E : IntermediateField F (AlgebraicClosure F)) [NumberField E] [IsGalois F E]
    (h : i ≤ j) : relationIdeles ι j E →* relationIdeles ι i E where
  toFun p := ⟨p.val ∘ incX ι h, by
    simp only [Function.comp_apply, map_zero, equivMaps.zero], by
    intro x y
    simp only [Function.comp_apply, map_add, equivMaps.add], by
    intro g x
    simp only [Function.comp_apply, incX_actX, equivMaps.act]⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem downC_ideleC (h : i ≤ j) (p : relationIdeles ι j E) :
    downC ι h (ideleC ι j E p) = ideleC ι i E (restrictIdeles ι E h p) := by
  let u := realizeU ι j E p
  let x : adelicZ ι j := ⟨(1, u.val), continuous_const, fun _ _ => by simp,
    fun g => by simpa using u.property g⟩
  let v := realizeU ι i E (restrictIdeles ι E h p)
  let y : adelicZ ι i := ⟨(1, v.val), continuous_const, fun _ _ => by simp,
    fun g => by simpa using v.property g⟩
  have e : downZ ι h x = y := by
    apply Subtype.ext
    exact Prod.ext (funext fun _ => map_one (downT ι Ā h)) rfl
  exact congrArg (fun a => projC ι i (cls ι i a)) e

end Langlands.Endoscopy.Rigid.Global.LevelFirst
