import Mathlib.Order.SupIndep
import Mathlib.Order.ModularLattice
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# Decomposition along an increasing chain with complements

In a complete modular lattice, let `a 0 ≤ a 1 ≤ ⋯` be increasing and `b 0 ≥ b 1 ≥ ⋯`
decreasing with `b 0 = ⊤` and `a n` a complement of `b (n + 1)` for every `n`. Then the
elements `a n ⊓ b n` are supremum-independent, every `a n` lies below their supremum, and if
`a N = ⊤` they have supremum `⊤` and vanish for `n > N`. For submodules this gives an
internal direct sum decomposition. The decomposition can be placed along a map `g` from `ℕ`
to an index type, with the family zero off the range of `g`.

This is the lattice form of the filtration argument for a decreasing chain of subgroups
`Y 1 ≥ Y 2 ≥ ⋯` acting through a finite group in characteristic zero. Take
`a n = V^{Y (n + 1)}`, `b 0 = ⊤`, and `b n = Coinvariants.ker` of `Y n` for `n ≥ 1`. For
`n ≥ 1` the piece `a n ⊓ b n` is the part of `V` on which `Y (n + 1)` acts trivially and
`Y n` has no nonzero fixed vectors, and the piece `a 0 ⊓ b 0` is `V^{Y 1}`.
-/

namespace Langlands.ComplementChain

variable {α : Type*} [CompleteLattice α] [IsModularLattice α] {a b : ℕ → α}

theorem sup_inf_succ_eq (ha : Monotone a) (hc : ∀ n, IsCompl (a n) (b (n + 1))) (n : ℕ) :
    a n ⊔ a (n + 1) ⊓ b (n + 1) = a (n + 1) := by
  rw [inf_comm, ← sup_inf_assoc_of_le _ (ha (by omega : n ≤ n + 1)), (hc n).sup_eq_top,
    top_inf_eq]

theorem le_iSup_inf (ha : Monotone a) (hb0 : b 0 = ⊤) (hc : ∀ n, IsCompl (a n) (b (n + 1)))
    (n : ℕ) : a n ≤ ⨆ m, a m ⊓ b m := by
  induction n with
  | zero =>
    calc a 0 = a 0 ⊓ b 0 := by rw [hb0, inf_top_eq]
      _ ≤ _ := le_iSup (fun m => a m ⊓ b m) 0
  | succ n ih =>
    rw [← sup_inf_succ_eq ha hc n]
    exact sup_le ih (le_iSup (fun m => a m ⊓ b m) (n + 1))

theorem iSup_inf_eq_top (ha : Monotone a) (hb0 : b 0 = ⊤)
    (hc : ∀ n, IsCompl (a n) (b (n + 1))) {N : ℕ} (hN : a N = ⊤) :
    ⨆ m, a m ⊓ b m = ⊤ :=
  eq_top_iff.2 <| hN ▸ le_iSup_inf ha hb0 hc N

omit [IsModularLattice α] in
theorem inf_eq_bot_of_lt (hb : Antitone b) (hc : ∀ n, IsCompl (a n) (b (n + 1))) {N n : ℕ}
    (hN : a N = ⊤) (hn : N < n) : a n ⊓ b n = ⊥ := by
  have h : b (N + 1) = ⊥ := by
    have := (hc N).inf_eq_bot
    rwa [hN, top_inf_eq] at this
  exact eq_bot_iff.2 (inf_le_right.trans ((hb hn).trans h.le))

theorem iSupIndep_inf (ha : Monotone a) (hb : Antitone b)
    (hc : ∀ n, IsCompl (a n) (b (n + 1))) : iSupIndep fun n => a n ⊓ b n := by
  rw [iSupIndep_def]
  intro n
  cases n with
  | zero =>
    have hle : (⨆ (j) (_ : j ≠ 0), a j ⊓ b j) ≤ b 1 :=
      iSup₂_le fun j hj => inf_le_right.trans (hb (Nat.one_le_iff_ne_zero.2 hj))
    exact (hc 0).disjoint.mono inf_le_left hle
  | succ n =>
    have hle : (⨆ (j) (_ : j ≠ n + 1), a j ⊓ b j) ≤ b (n + 1 + 1) ⊔ a n := by
      refine iSup₂_le fun j hj => ?_
      rcases lt_or_gt_of_ne hj with h | h
      · exact inf_le_left.trans ((ha (Nat.lt_succ_iff.1 h)).trans le_sup_right)
      · exact inf_le_right.trans ((hb (Nat.succ_le_of_lt h)).trans le_sup_left)
    refine Disjoint.mono_right hle ?_
    have h1 : (b (n + 1 + 1) ⊔ a n) ⊓ b (n + 1) = b (n + 1 + 1) := by
      rw [sup_inf_assoc_of_le _ (hb (Nat.le_succ _)), (hc n).inf_eq_bot, sup_bot_eq]
    rw [disjoint_iff, inf_assoc, inf_comm (b (n + 1)), h1]
    exact (hc (n + 1)).inf_eq_bot

section Reindex

omit [IsModularLattice α]

variable {κ ι : Type*} {g : κ → ι} {u : κ → α} {M : ι → α}

/-- A family `M` that agrees with `u` along `g` and is `⊥` off the range of `g` is independent
when `u` is; `g` need not be injective. -/
theorem iSupIndep_of_comp (hMg : ∀ n, M (g n) = u n)
    (hM : ∀ x, x ∉ Set.range g → M x = ⊥) (hu : iSupIndep u) : iSupIndep M := by
  rw [iSupIndep_def]
  intro x
  by_cases hx : x ∈ Set.range g
  · obtain ⟨n, rfl⟩ := hx
    rw [hMg]
    refine (hu n).mono_right (iSup₂_le fun y hy => ?_)
    by_cases hy' : y ∈ Set.range g
    · obtain ⟨m, rfl⟩ := hy'
      rw [hMg]
      exact le_iSup₂_of_le (f := fun j (_ : j ≠ n) => u j) m (fun h => hy (h ▸ rfl)) le_rfl
    · rw [hM y hy']
      exact bot_le
  · rw [hM x hx]
    exact disjoint_bot_left

theorem iSup_eq_of_comp (hMg : ∀ n, M (g n) = u n) (hM : ∀ x, x ∉ Set.range g → M x = ⊥) :
    ⨆ x, M x = ⨆ n, u n := by
  refine le_antisymm (iSup_le fun x => ?_) (iSup_le fun n => hMg n ▸ le_iSup M (g n))
  by_cases hx : x ∈ Set.range g
  · obtain ⟨n, rfl⟩ := hx
    rw [hMg]
    exact le_iSup u n
  · rw [hM x hx]
    exact bot_le

theorem support_subset_image (hMg : ∀ n, M (g n) = u n)
    (hM : ∀ x, x ∉ Set.range g → M x = ⊥) :
    {x | M x ≠ ⊥} ⊆ g '' {n | u n ≠ ⊥} := by
  intro x hx
  by_cases hr : x ∈ Set.range g
  · obtain ⟨n, rfl⟩ := hr
    exact ⟨n, by simpa [hMg] using hx, rfl⟩
  · exact absurd (hM x hr) hx

end Reindex

/-- The chain decomposition for submodules, placed along a map `g : ℕ → ι`: the
family `M` with `M (g n) = a n ⊓ b n` and `M = ⊥` off the range of `g` is an internal direct
sum decomposition with finitely many nonzero terms. -/
theorem isInternal_of_chain {R V ι : Type*} [Ring R] [AddCommGroup V] [Module R V]
    [DecidableEq ι] {a b : ℕ → Submodule R V} (ha : Monotone a) (hb : Antitone b)
    (hb0 : b 0 = ⊤) (hc : ∀ n, IsCompl (a n) (b (n + 1))) {N : ℕ} (hN : a N = ⊤)
    {g : ℕ → ι} {M : ι → Submodule R V}
    (hMg : ∀ n, M (g n) = a n ⊓ b n) (hM : ∀ x, x ∉ Set.range g → M x = ⊥) :
    DirectSum.IsInternal M ∧ {x | M x ≠ ⊥}.Finite := by
  refine ⟨DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_of_comp hMg hM (iSupIndep_inf ha hb hc)) ?_, ?_⟩
  · rw [iSup_eq_of_comp hMg hM]
    exact iSup_inf_eq_top ha hb0 hc hN
  · refine ((Set.finite_le_nat N).image g).subset ((support_subset_image hMg hM).trans ?_)
    refine Set.image_mono fun n hn => ?_
    by_contra h
    exact hn (inf_eq_bot_of_lt hb hc hN (not_le.1 h))

end Langlands.ComplementChain
