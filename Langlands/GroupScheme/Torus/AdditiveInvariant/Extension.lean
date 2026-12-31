import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.Algebra.Exact.Basic
import Mathlib.Tactic.Abel
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

noncomputable section

universe u v

namespace Langlands.TorusInvariant

variable {R : Type u} [Ring R] {V : Type v} [AddCommGroup V]

abbrev Value (R : Type u) [Ring R] (V : Type v) :=
  ∀ (M : Type u) [AddCommGroup M] [Module R M], V

def Additive (w : Value R V) : Prop :=
  ∀ {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C] [Module.Finite ℤ B]
    (i : A →ₗ[R] B) (p : B →ₗ[R] C), Function.Injective i → Function.Exact i p →
    Function.Surjective p → w B = w A + w C

def LatticeAdditive (w : Value R V) : Prop :=
  ∀ {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C] [Module.Finite ℤ B] [Module.Free ℤ B]
    [Module.Free ℤ C] (i : A →ₗ[R] B) (p : B →ₗ[R] C), Function.Injective i →
    Function.Exact i p → Function.Surjective p → w B = w A + w C

variable {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C]

lemma finite_sub [Module.Finite ℤ A] (P : Submodule R A) : Module.Finite ℤ P :=
  Module.Finite.of_injective P.subtype.toAddMonoidHom.toIntLinearMap P.subtype_injective

lemma free_sub [Module.Finite ℤ A] [Module.Free ℤ A] (P : Submodule R A) : Module.Free ℤ P := by
  let f := P.subtype.toAddMonoidHom.toIntLinearMap
  exact Module.Free.of_equiv (LinearEquiv.ofInjective f P.subtype_injective).symm

variable {w : Value R V}

lemma Additive.zero (h : Additive w) (A : Type u) [AddCommGroup A] [Module R A]
    [Subsingleton A] : w A = 0 := by
  have : Module.Finite ℤ A := Module.Finite.of_finite
  have H := h (LinearMap.id : A →ₗ[R] A) LinearMap.id Function.injective_id
    (fun a => ⟨fun _ => ⟨a,rfl⟩, fun _ => Subsingleton.elim _ _⟩) Function.surjective_id
  exact (add_left_cancel (H.symm.trans (add_zero _).symm))

lemma Additive.congr (h : Additive w) [Module.Finite ℤ B] (e : A ≃ₗ[R] B) : w A = w B := by
  let Z := (⊥ : Submodule R B)
  have H := h e.toLinearMap (0 : B →ₗ[R] Z) e.injective
    (fun b => ⟨fun _ => e.surjective b, fun _ => rfl⟩) (fun _ => ⟨0, Subsingleton.elim _ _⟩)
  rw [H, h.zero Z, add_zero]

lemma Additive.quot (h : Additive w) [Module.Finite ℤ B] (S : Submodule R B) :
    w B = w S + w (B ⧸ S) :=
  h S.subtype S.mkQ S.subtype_injective (LinearMap.exact_subtype_mkQ S) S.mkQ_surjective

lemma LatticeAdditive.compare (h : LatticeAdditive w)
    [Module.Finite ℤ A] [Module.Free ℤ A] [Module.Finite ℤ B] [Module.Free ℤ B]
    (p : A →ₗ[R] C) (q : B →ₗ[R] C) (hp : Function.Surjective p) (hq : Function.Surjective q) :
    w A - w (LinearMap.ker p) = w B - w (LinearMap.ker q) := by
  let P := LinearMap.ker (p.coprod (-q))
  have mem (a : A) (b : B) : (a,b) ∈ P ↔ p a = q b := by
    simp [P, LinearMap.mem_ker, ← sub_eq_add_neg, sub_eq_zero]
  have := finite_sub P
  have := free_sub P
  let i := (LinearMap.inl R A B ∘ₗ (LinearMap.ker p).subtype).codRestrict P
    (fun a => (mem a 0).2 ((LinearMap.mem_ker.mp a.2).trans (map_zero q).symm))
  let j := (LinearMap.inr R A B ∘ₗ (LinearMap.ker q).subtype).codRestrict P
    (fun b => (mem 0 b).2 ((map_zero p).trans (LinearMap.mem_ker.mp b.2).symm))
  have h₁ := h i (LinearMap.snd R A B ∘ₗ P.subtype)
    (fun a b e => Subtype.ext (congrArg (fun z : P => z.val.1) e)) (by
      rintro ⟨⟨a,b⟩,hab⟩
      change b = 0 ↔ _
      constructor
      · rintro rfl
        exact ⟨⟨a, (mem a 0).1 hab |>.trans (map_zero q)⟩, rfl⟩
      · rintro ⟨x,hx⟩
        exact (congrArg (fun z : P => z.val.2) hx).symm)
    (fun b => let ⟨a,ha⟩ := hp (q b); ⟨⟨(a,b), (mem a b).2 ha⟩, rfl⟩)
  have h₂ := h j (LinearMap.fst R A B ∘ₗ P.subtype)
    (fun a b e => Subtype.ext (congrArg (fun z : P => z.val.2) e)) (by
      rintro ⟨⟨a,b⟩,hab⟩
      change a = 0 ↔ _
      constructor
      · rintro rfl
        exact ⟨⟨b, ((mem 0 b).1 hab).symm.trans (map_zero p)⟩, rfl⟩
      · rintro ⟨x,hx⟩
        exact (congrArg (fun z : P => z.val.1) hx).symm)
    (fun a => let ⟨b,hb⟩ := hq (p a); ⟨⟨(a,b), (mem a b).2 hb.symm⟩, rfl⟩)
  rw [sub_eq_sub_iff_add_eq_add, add_comm, ← h₂, h₁, add_comm]

variable [Module.Finite ℤ R] [Module.Free ℤ R]

open Classical in
def extend (w : Value R V) : Value R V := fun M _ _ =>
  if _h : Module.Finite R M then
    let p := (Module.Finite.exists_fin' R M).choose_spec.choose
    w (Fin (Module.Finite.exists_fin' R M).choose → R) - w (LinearMap.ker p)
  else 0

lemma LatticeAdditive.extend_eq (h : LatticeAdditive w)
    [Module.Finite ℤ B] [Module.Free ℤ B] (p : B →ₗ[R] C) (hp : Function.Surjective p) :
    extend w C = w B - w (LinearMap.ker p) := by
  have : Module.Finite ℤ C := Module.Finite.of_surjective p.toAddMonoidHom.toIntLinearMap hp
  have hC := Module.Finite.of_restrictScalars_finite ℤ R C
  rw [extend, dite_eq_left hC]
  exact h.compare _ p (Module.Finite.exists_fin' R C).choose_spec.choose_spec hp

lemma LatticeAdditive.agrees (h : LatticeAdditive w) (B : Type u) [AddCommGroup B] [Module R B]
    [Module.Finite ℤ B] [Module.Free ℤ B] : extend w B = w B := by
  let f : B →ₗ[R] B := LinearMap.id
  rw [h.extend_eq f Function.surjective_id, sub_eq_iff_eq_add, add_comm]
  exact h _ _ (LinearMap.ker f).subtype_injective (LinearMap.exact_subtype_ker_map f)
    Function.surjective_id

omit [Module.Finite ℤ R] [Module.Free ℤ R] in
lemma LatticeAdditive.congr (h : LatticeAdditive w)
    [Module.Finite ℤ B] [Module.Free ℤ B] (e : A ≃ₗ[R] B) : w A = w B := by
  let Z := (⊥ : Submodule R B)
  have := free_sub Z
  let z : B →ₗ[R] Z := 0
  have h₁ := h e.toLinearMap z e.injective (fun b => ⟨fun _ => e.surjective b, fun _ => rfl⟩)
    (fun _ => ⟨0, Subsingleton.elim _ _⟩)
  have h₂ := h LinearMap.id z Function.injective_id (fun b => ⟨fun _ => ⟨b,rfl⟩, fun _ => rfl⟩)
    (fun _ => ⟨0, Subsingleton.elim _ _⟩)
  exact add_right_cancel (h₁.symm.trans h₂)

lemma LatticeAdditive.additive (h : LatticeAdditive w) : Additive (extend w) := by
  intro A B C _ _ _ _ _ _ _ i p hi he hp
  have := Module.Finite.of_restrictScalars_finite ℤ R B
  obtain ⟨n,q,hq⟩ := Module.Finite.exists_fin' R B
  let K := LinearMap.ker (p ∘ₗ q)
  have := finite_sub K
  have := free_sub K
  let e := LinearEquiv.ofInjective i hi
  let f : K →ₗ[R] A := e.symm.toLinearMap ∘ₗ (q ∘ₗ K.subtype).codRestrict
    (LinearMap.range i) (fun x => (he _).mp x.2)
  have hf (x : K) : i (f x) = q x := congrArg Subtype.val (e.apply_symm_apply _)
  have hs : Function.Surjective f := by
    intro a
    obtain ⟨y,hy⟩ := hq (i a)
    have hy' : y ∈ K := (he _).mpr ⟨a,hy.symm⟩
    exact ⟨⟨y,hy'⟩, hi ((hf _).trans hy)⟩
  let j : LinearMap.ker f →ₗ[R] LinearMap.ker q :=
    (K.subtype ∘ₗ (LinearMap.ker f).subtype).codRestrict _ (fun x =>
      (hf x).symm.trans ((congrArg i (LinearMap.mem_ker.mp x.2)).trans (map_zero i)))
  have hj : Function.Bijective j := by
    refine ⟨fun x y heq => Subtype.ext (Subtype.ext (congrArg (fun z : LinearMap.ker q => z.val) heq)), ?_⟩
    intro x
    have hx : x.val ∈ K := (he _).mpr ⟨0, (map_zero i).trans (LinearMap.mem_ker.mp x.2).symm⟩
    exact ⟨⟨⟨x,hx⟩, hi ((hf _).trans ((LinearMap.mem_ker.mp x.2).trans (map_zero i).symm))⟩, rfl⟩
  have := finite_sub (LinearMap.ker q)
  have := free_sub (LinearMap.ker q)
  have hker := LatticeAdditive.congr (w := w) (A := LinearMap.ker f) (B := LinearMap.ker q) h (LinearEquiv.ofBijective j hj)
  rw [h.extend_eq q hq, h.extend_eq f hs, h.extend_eq (p ∘ₗ q) (hp.comp hq),
    hker]
  dsimp only [K]
  abel

end Langlands.TorusInvariant
