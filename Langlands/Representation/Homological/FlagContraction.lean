import Langlands.Representation.Homological.FlagPrism
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Filter.AtTopBot.Finite

/-! # Exactness of flags bounded by a contracting operator -/

noncomputable section
namespace Langlands.SmoothRep.Flag

open Finsupp Filter

universe u v

/-- The interval from `δ y` to `y` contains `x`. -/
def Near {α : Type u} [LE α] (δ : α → α) (x y : α) : Prop := x ≤ y ∧ δ y ≤ x

/-- A contraction of a join semilattice. -/
structure Shrink {α : Type u} [SemilatticeSup α] (δ : α → α) : Prop where
  le : ∀ x, δ x ≤ x
  sup : ∀ x y, δ (x ⊔ y) = δ x ⊔ δ y
  small : ∀ x y, ∀ᶠ n : ℕ in atTop, δ^[n] x ≤ y

variable {α : Type u} [SemilatticeSup α] {δ : α → α}
  {V : Type v} [AddCommGroup V] [Module ℂ V] {c : Chain α V} {n : ℕ}

theorem Shrink.near_join (h : Shrink δ) (a : α) (x y : α) (hxy : Near δ x y) :
    Near δ (x ⊔ a) (y ⊔ a) :=
  ⟨sup_le_sup hxy.1 le_rfl, by rw [h.sup]; exact sup_le_sup hxy.2 (h.le a)⟩

theorem Shrink.near_step (h : Shrink δ) (a : α) (x y : α) (hxy : Near δ x y) :
    Near δ (x ⊔ δ a) (y ⊔ a) :=
  ⟨sup_le_sup hxy.1 (h.le a), by rw [h.sup]; exact sup_le_sup hxy.2 le_rfl⟩

theorem Shrink.fill_join (h : Shrink δ) (hc : On (Weak (Near δ) n) c) (hz : d c = 0)
    {a : α} (ha : ∀ l ∈ c.support, ∀ x ∈ l, x ≤ a) (i : ℕ) :
    ∃ b : Chain α V, On (Weak (Near δ) (n + 1)) b ∧ d b = move (· ⊔ δ^[i] a) c := by
  induction i with
  | zero =>
    change ∃ b, _ ∧ d b = move (· ⊔ a) c
    refine ⟨cone a (move (· ⊔ a) c), ?_, by rw [d_cone, d_move, hz, map_zero, map_zero, sub_zero]⟩
    have hc' : On (fun l => Weak (Near δ) n l ∧ ∀ x ∈ l, x ≤ a) c :=
      fun l hl => ⟨hc _ hl, ha _ hl⟩
    refine On.cone (P := fun l => Weak (Near δ) n l ∧ ∀ x ∈ l, x = a) ?_ ?_
    · refine hc'.push (f := List.map (· ⊔ a)) ?_
      rintro l ⟨⟨hl, e⟩, hla⟩
      refine ⟨⟨List.pairwise_map.mpr (hl.imp (fun hxy => h.near_join a _ _ hxy)),
        by simp [e]⟩, ?_⟩
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact sup_eq_right.mpr (hla _ hy)
    · rintro l ⟨⟨hl, e⟩, hla⟩
      refine ⟨List.pairwise_cons.mpr ⟨?_, hl⟩, by simp [e]⟩
      intro x hx
      rw [hla x hx]
      exact ⟨le_rfl, h.le _⟩
  | succ i ih =>
    obtain ⟨b, hb, eb⟩ := ih
    rw [Function.iterate_succ_apply']
    let t := δ^[i] a
    let f : α → α := (· ⊔ δ t)
    let g : α → α := (· ⊔ t)
    refine ⟨b - prism f g c, hb.sub (On.prism f g (h.near_join _) (h.near_join _)
      (h.near_step _) (fun x => h.near_step t x x ⟨le_rfl, h.le x⟩) hc), ?_⟩
    have hp := d_prism f g c
    rw [hz, map_zero, add_zero] at hp
    change d _ = move f c
    change d b = move g c at eb
    rw [map_sub, eb, hp, sub_sub_cancel]

/-- Every cycle of strict flags bounds, including in length zero. -/
theorem Shrink.exact [Nonempty α] (h : Shrink δ) (hc : On (Strict (Near δ) n) c)
    (hz : d c = 0) : ∃ b : Chain α V, On (Strict (Near δ) (n + 1)) b ∧ d b = c := by
  classical
  let s : Finset α := c.support.biUnion List.toFinset
  have hs (l) (hl : l ∈ c.support) (x) (hx : x ∈ l) : x ∈ s :=
    Finset.mem_biUnion.mpr ⟨l, hl, List.mem_toFinset.mpr hx⟩
  obtain ⟨a, ha⟩ := s.finite_toSet.bddAbove
  obtain ⟨i, hi⟩ := (eventually_all_finset s |>.mpr (fun x _ => h.small a x)).exists
  obtain ⟨b, hb, eb⟩ := h.fill_join (hc.mono fun _ hl => hl.1) hz
    (a := a) (fun l hl x hx => ha (hs l hl x hx)) i
  have he : move (· ⊔ δ^[i] a) c = c := by
    have hs' : On (fun l => ∀ x ∈ l, x ∈ s) c := hs
    refine hs'.induction (motive := fun z => move (· ⊔ δ^[i] a) z = z) (map_zero _) ?_ ?_
    · intro x y hx hy; rw [map_add, hx, hy]
    · intro l hl v
      rw [move_single, List.map_congr_left (f := (· ⊔ δ^[i] a)) (g := id)
        (fun x hx => sup_eq_left.mpr (hi x (hl x hx))), List.map_id]
  exact ⟨regular b, hb.regular_strict, by
    rw [hb.d_regular (fun _ _ hxy => hxy.1), eb, he, hc.regular_eq]⟩

end Langlands.SmoothRep.Flag
