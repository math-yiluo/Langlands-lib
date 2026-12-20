import Langlands.Endoscopy.Weighted.ToralLabel
import Mathlib.Basic.Complex.Basic

/-! # Induction for weighted facet reductions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard

universe i x y

/-- Data controlling a paired facet calculation. The test depth is `level / grid`.
Only terms obtained by raising depth in the same datum need a common grid. -/
structure FacetDepth (k : Type*) [Field k] where
  D : BasedDatum.{i,x,y}
  label : ToralLabel D k
  grid : ℕ
  pos : 0 < grid
  level : ℤ

namespace FacetDepth

variable {k : Type*} [Field k] (a b : FacetDepth.{i,x,y} k)

def depth : ℚ := (a.level : ℚ) / a.grid

def roots : ℕ := Nat.card a.D.I

def Head (r : ℚ) : Prop := ∃ Z l, a.label = (r, Z) :: l

/-- Number of grid steps needed to reach or pass the first toral depth. -/
def distance : ℕ :=
  match a.label with
  | [] => 0
  | (r, _) :: _ => ⌈r * a.grid - a.level⌉₊

theorem Head.distance_eq {a : FacetDepth.{i,x,y} k} {r : ℚ} (h : a.Head r) :
    a.distance = ⌈r * a.grid - a.level⌉₊ := by
  obtain ⟨Z, l, hl⟩ := h
  simp only [distance, hl]

theorem distance_lt {r : ℚ} (ha : a.Head r) (hb : b.Head r)
    (hr : a.depth < r) (he : b.grid = a.grid) (hd : a.depth < b.depth) :
    b.distance < a.distance := by
  have hpos : 0 < (a.grid : ℚ) := by exact_mod_cast a.pos
  unfold depth at hr hd
  rw [he] at hd
  have hl : a.level < b.level := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hpos).mp hd
  have hle : (a.level : ℚ) + 1 ≤ b.level := by exact_mod_cast (show a.level + 1 ≤ b.level by omega)
  rw [ha.distance_eq, hb.distance_eq, he]
  by_cases h : 0 ≤ r * a.grid - b.level
  · apply Nat.lt_ceil.mpr
    linarith [Nat.ceil_lt_add_one h]
  · rw [Nat.ceil_eq_zero.mpr (le_of_not_ge h)]
    exact Nat.ceil_pos.mpr (sub_pos.mpr ((div_lt_iff₀ hpos).mp hr))

/-- A strict Levi or a smaller centralizer allows a fresh label. When the
number of roots does not drop, central descent consumes a leading term. -/
def Descends : Prop :=
  b.roots < a.roots ∨ (b.roots = a.roots ∧ b.label.length < a.label.length)

/-- In depth raising, the strict Levi contributions may have arbitrary
test depths. The ambient terms retain the toral depths. -/
def Raises (r : ℚ) : Prop :=
  b.roots < a.roots ∨ (b.roots = a.roots ∧ b.label.length = a.label.length ∧
    b.Head r ∧ b.grid = a.grid ∧ a.depth < b.depth)

theorem roots_lt (f : b.D.I ↪ a.D.I) (hf : ¬ Function.Surjective f) :
    b.roots < a.roots := by
  let _ := Fintype.ofFinite a.D.I
  let _ := Fintype.ofFinite b.D.I
  rw [roots, roots, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_not_surjective f f.injective hf

theorem descends_of_shorter (f : b.D.I ↪ a.D.I) (hl : b.label.length < a.label.length) :
    a.Descends b := by
  rcases (Nat.card_le_card_of_injective f f.injective).lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, hl⟩

end FacetDepth

namespace FacetInduction

variable {k : Type*} [Field k] {ι : Type*}
  (d : ι → FacetDepth.{i,x,y} k) (v w : ι → ℂ)

/-- A finite combination with coefficients common to the two fields.
Terms moved to the other side of an identity have negative coefficients. -/
def Expansion (a : ι) (P : FacetDepth.{i,x,y} k → Prop) : Prop :=
  ∃ (s : Finset ι) (c : ι → ℂ),
    (∀ b ∈ s, P (d b)) ∧
    v a = ∑ b ∈ s, c b * v b ∧ w a = ∑ b ∈ s, c b * w b

/-- Isolate the ambient term of the two descent identities. The sets on
the two sides may overlap. -/
theorem Expansion.of_balance {a : ι} {P : FacetDepth.{i,x,y} k → Prop}
    (s t : Finset ι) (c f : ι → ℂ)
    (hs : ∀ b ∈ s, P (d b)) (ht : ∀ b ∈ t, P (d b))
    (hv : v a + ∑ b ∈ t, f b * v b = ∑ b ∈ s, c b * v b)
    (hw : w a + ∑ b ∈ t, f b * w b = ∑ b ∈ s, c b * w b) :
    Expansion d v w a P := by
  classical
  let g := fun b => (if b ∈ s then c b else 0) - (if b ∈ t then f b else 0)
  have hg (u : ι → ℂ) :
      ∑ b ∈ s ∪ t, g b * u b = (∑ b ∈ s, c b * u b) - ∑ b ∈ t, f b * u b := by
    have h₁ : (s ∪ t).filter (· ∈ s) = s := by ext; simp
    have h₂ : (s ∪ t).filter (· ∈ t) = t := by ext; simp
    simp only [g, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
      ← Finset.sum_filter, h₁, h₂]
  refine ⟨s ∪ t, g, fun b hb => (Finset.mem_union.mp hb).elim (hs b) (ht b), ?_, ?_⟩
  · rw [hg, ← hv, add_sub_cancel_right]
  · rw [hg, ← hw, add_sub_cancel_right]

theorem Expansion.eq {d : ι → FacetDepth.{i,x,y} k} {v w : ι → ℂ} {a : ι}
    {P : FacetDepth.{i,x,y} k → Prop} (h : Expansion d v w a P)
    (ih : ∀ b, P (d b) → v b = w b) : v a = w a := by
  obtain ⟨s, c, hs, hv, hw⟩ := h
  rw [hv, hw]
  exact Finset.sum_congr rfl fun b hb => congrArg (c b * ·) (ih b (hs b hb))

/-- The induction of Waldspurger §7.3, including both kinds of strict
Levi correction. The index may include ordinary classes and facet tests. -/
theorem compare
    (base : ∀ a, (d a).label = [] → v a = w a)
    (support : ∀ a r, (d a).Head r → r < (d a).depth → v a = 0 ∧ w a = 0)
    (descend : ∀ a r, (d a).Head r → r = (d a).depth →
      Expansion d v w a (d a).Descends)
    (raise : ∀ a r, (d a).Head r → (d a).depth < r →
      Expansion d v w a (fun b => (d a).Raises b r)) (a : ι) : v a = w a := by
  suffices h : ∀ n, ∀ a, (d a).roots = n → v a = w a from h _ a rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    suffices h : ∀ m, ∀ a, (d a).label.length = m → (d a).roots = n → v a = w a from
      fun a => h _ a rfl
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih' =>
      suffices h : ∀ t, ∀ a, (d a).distance = t → (d a).label.length = m →
          (d a).roots = n → v a = w a from fun a => h _ a rfl
      intro t
      induction t using Nat.strong_induction_on with
      | h t ih'' =>
        intro a ht hm hn
        cases hl : (d a).label with
        | nil => exact base a hl
        | cons z l =>
          have ha : (d a).Head z.1 := ⟨z.2, l, hl⟩
          rcases lt_trichotomy z.1 (d a).depth with h | h | h
          · exact (support a _ ha h).1.trans (support a _ ha h).2.symm
          · apply (descend a _ ha h).eq
            intro b hb
            rcases hb with hr | ⟨hr, hs⟩
            · exact ih _ (hr.trans_eq hn) b rfl
            · exact ih' _ (hs.trans_eq hm) b rfl (hr.trans hn)
          · apply (raise a _ ha h).eq
            intro b hb
            rcases hb with hr | ⟨hr, hs, hb, he, hd⟩
            · exact ih _ (hr.trans_eq hn) b rfl
            · have ht' := (d a).distance_lt (d b) ha hb h he hd
              exact ih'' _ (ht'.trans_eq ht) b rfl (hs.trans hm) (hr.trans hn)

end FacetInduction
end Langlands.Endoscopy.Weighted
