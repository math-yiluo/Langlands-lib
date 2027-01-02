import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Abel

/-! # The augmented boundary on lists with vector coefficients -/

noncomputable section

namespace Langlands.SmoothRep.Flag

open Finsupp

universe u v
variable {α : Type u} {V : Type v} [AddCommGroup V]

abbrev Chain (α : Type u) (V : Type v) [Zero V] := List α →₀ V

/-- Support in a specified family of lists. -/
def On (P : List α → Prop) (c : Chain α V) : Prop := ∀ l ∈ c.support, P l

variable {P Q : List α → Prop} {c b : Chain α V}

theorem On.mono (h : On P c) (f : ∀ l, P l → Q l) : On Q c :=
  fun l hl => f l (h l hl)

theorem on_zero : On P (0 : Chain α V) := by simp [On]

theorem on_single {l : List α} (hl : P l) (v : V) : On P (single l v) := by
  classical
  intro m hm
  have : m = l := by simpa using (support_single_subset hm)
  exact this.symm ▸ hl

theorem On.add (h : On P c) (k : On P b) : On P (c + b) := by
  classical
  intro m hm
  exact (Finset.mem_union.mp (support_add hm)).elim (h m) (k m)

theorem On.sub (h : On P c) (k : On P b) : On P (c - b) := by
  classical
  intro m hm
  exact (Finset.mem_union.mp (support_sub hm)).elim (h m) (k m)

@[elab_as_elim] theorem On.induction {motive : Chain α V → Prop} {c : Chain α V} (h : On P c)
    (zero : motive 0) (add : ∀ x y, motive x → motive y → motive (x + y))
    (one : ∀ l, P l → ∀ v : V, motive (single l v)) : motive c := by
  classical
  suffices ∀ s : Finset (List α), s ⊆ c.support → motive (∑ l ∈ s, single l (c l)) from
    by
      have H : motive (c.sum single) := this c.support (Finset.Subset.refl _)
      rwa [sum_single] at H
  intro s
  induction s using Finset.induction_on with
  | empty => simp [zero]
  | @insert a s ha ih =>
    intro hs
    rw [Finset.sum_insert ha]
    exact add _ _ (one a (h _ (hs (Finset.mem_insert_self _ _))) _) (ih
      (Finset.Subset.trans (Finset.subset_insert _ _) hs))

variable [Module ℂ V]

/-- Apply a function to indices and a linear map to coefficients, adding collisions. -/
def push (f : List α → List α) (a : V →ₗ[ℂ] V) : Chain α V →ₗ[ℂ] Chain α V :=
  lsum ℂ fun l => (lsingle (f l)).comp a

@[simp] theorem push_single (f : List α → List α) (a : V →ₗ[ℂ] V) (l : List α) (v : V) :
    push f a (single l v) = single (f l) (a v) := by simp [push]

theorem On.push {f : List α → List α} {a : V →ₗ[ℂ] V} (h : On P c)
    (hf : ∀ l, P l → Q (f l)) : On Q (Flag.push f a c) := by
  refine h.induction (motive := fun z => On Q (Flag.push f a z)) ?_ ?_ ?_
  · rw [map_zero]; exact on_zero
  · intro x y hx hy; rw [map_add]; exact hx.add hy
  · intro l hl v; rw [push_single]; exact on_single (hf l hl) _

def cone (x : α) : Chain α V →ₗ[ℂ] Chain α V := push (x :: ·) LinearMap.id

@[simp] theorem cone_single (x : α) (l : List α) (v : V) :
    cone x (single l v) = single (x :: l) v := by simp [cone]

theorem On.cone {x : α} (h : On P c) (hf : ∀ l, P l → Q (x :: l)) :
    On Q (Flag.cone x c) := h.push hf

def faces : List α → V →ₗ[ℂ] Chain α V
  | [] => 0
  | x :: l => lsingle l - (cone x).comp (faces l)

/-- Alternating deletion, with the empty list at the augmentation. -/
def d : Chain α V →ₗ[ℂ] Chain α V := lsum ℂ faces

@[simp] theorem d_nil (v : V) : d (single ([] : List α) v) = 0 := by rw [d, lsum_single, faces]; rfl

theorem d_cons (x : α) (l : List α) (v : V) :
    d (single (x :: l) v) = single l v - cone x (d (single l v)) := by simp [d, faces]

theorem d_cone (x : α) (z : Chain α V) : d (cone x z) = z - cone x (d z) := by
  induction z using induction_linear with
  | zero => simp
  | add _ _ h k => rw [map_add, map_add, h, k, map_add, map_add]; abel
  | single l v => rw [cone_single, d_cons]

@[simp] theorem dd (z : Chain α V) : d (d z) = 0 := by
  induction z using induction_linear with
  | zero => simp
  | add _ _ h k => simp only [map_add, h, k, add_zero]
  | single l v =>
    induction l with
    | nil => simp
    | cons x l ih => rw [d_cons, map_sub, d_cone, ih, map_zero, sub_zero, sub_self]

theorem push_cone (f : α → α) (a : V →ₗ[ℂ] V) (x : α) (z : Chain α V) :
    push (List.map f) a (cone x z) = cone (f x) (push (List.map f) a z) := by
  induction z using induction_linear with
  | zero => simp
  | add _ _ h k => simp only [map_add, h, k]
  | single l v => simp

theorem d_push (f : α → α) (a : V →ₗ[ℂ] V) (z : Chain α V) :
    d (push (List.map f) a z) = push (List.map f) a (d z) := by
  induction z using induction_linear with
  | zero => simp
  | add _ _ h k => simp only [map_add, h, k]
  | single l v =>
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [push_single, List.map_cons, d_cons, d_cons, map_sub, push_cone, ← ih, push_single]

theorem on_faces (l : List α) (v : V) :
    On (fun m => m.Sublist l ∧ m.length + 1 = l.length) (d (single l v)) := by
  induction l with
  | nil => rw [d_nil]; exact on_zero
  | cons x l ih =>
    rw [d_cons]
    exact (on_single (P := fun m => m.Sublist (x :: l) ∧ m.length + 1 = (x :: l).length)
      ⟨List.Sublist.refl l |>.cons x, rfl⟩ v).sub (ih.cone fun _ hm =>
        ⟨hm.1.cons_cons x, congrArg Nat.succ hm.2⟩)

theorem On.boundary (h : On P c)
    (hf : ∀ l, P l → ∀ m : List α, m.Sublist l → m.length + 1 = l.length → Q m) :
    On Q (Flag.d c) := by
  refine h.induction (motive := fun z => On Q (Flag.d z)) ?_ ?_ ?_
  · rw [map_zero]; exact on_zero
  · intro x y hx hy; rw [map_add]; exact hx.add hy
  · intro l hl v; exact (on_faces l v).mono fun m hm => hf l hl m hm.1 hm.2

end Langlands.SmoothRep.Flag
