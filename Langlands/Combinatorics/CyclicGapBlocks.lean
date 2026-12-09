import Langlands.Combinatorics.CyclicGapIdentityStatement
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Block decomposition attached to a set of residues

Let `0 ∈ t ⊆ {0, …, m-1}`. The numbers `m - s` (`s ∈ t`) cut `{0, …, m-1}` into consecutive
blocks; the block ending just before `m - s` has length the cyclic gap of `t` at `s`. For
`b < m`, `blockStart m t b` is the largest `s ∈ t` with `s + b < m`, so that `b` lies in the
block ending just before `m - blockStart m t b`. This module proves the properties of this
decomposition and the resulting product identity

  `∏_{b < m} (Q^{m - blockStart b} - Q^b) = Q^{m(m-1)/2} ∏_{s ∈ t} ∏_{k=1}^{gap_t(s)} (Q^k - 1)`.

The left side is the order of a block-triangular matrix group over a finite field with `Q`
elements, whose column `b` is supported in the rows `a < m - blockStart b`.
-/

open Finset

namespace Langlands.Combinatorics

/-- For `b < m`, the largest `s ∈ t` with `s + b < m` (or `0` if there is none). -/
def blockStart (m : ℕ) (t : Finset ℕ) (b : ℕ) : ℕ :=
  (t.filter (· + b < m)).sup id

variable {m : ℕ} {t : Finset ℕ}

theorem le_blockStart {s b : ℕ} (hs : s ∈ t) (hsb : s + b < m) : s ≤ blockStart m t b :=
  le_sup (f := id) (mem_filter.mpr ⟨hs, hsb⟩)

theorem blockStart_mem_and (h0 : 0 ∈ t) {b : ℕ} (hb : b < m) :
    blockStart m t b ∈ t ∧ blockStart m t b + b < m := by
  have hne : (t.filter (· + b < m)).Nonempty := ⟨0, mem_filter.mpr ⟨h0, by omega⟩⟩
  obtain ⟨s, hs, hseq⟩ := exists_mem_eq_sup _ hne id
  rw [blockStart, hseq]
  exact mem_filter.mp hs

theorem blockStart_mem (h0 : 0 ∈ t) {b : ℕ} (hb : b < m) : blockStart m t b ∈ t :=
  (blockStart_mem_and h0 hb).1

theorem blockStart_add_lt (h0 : 0 ∈ t) {b : ℕ} (hb : b < m) : blockStart m t b + b < m :=
  (blockStart_mem_and h0 hb).2

theorem blockStart_antitone {b b' : ℕ} (hbb' : b ≤ b') :
    blockStart m t b' ≤ blockStart m t b :=
  sup_mono (fun s hs => by
    rw [mem_filter] at hs ⊢
    exact ⟨hs.1, by omega⟩)

/-- Rewriting the entry inequalities as a column support condition: for `0 ∈ t` and `b < m`, some
`s ∈ t` has `b + s < m ≤ a + s` exactly when `m - blockStart m t b ≤ a`. The statement is purely
arithmetic. For `0 ∈ t ⊆ range m` these inequalities are the ones that describe the reduction of
the parahoric order `𝔄_t`
(`Langlands.HarmonicAnalysis.EulerPoincare.mem_parahoricOrder_iff_matResidue`); for indices
outside `range m` they need not be. -/
theorem exists_mem_iff_sub_blockStart_le (h0 : 0 ∈ t) {a b : ℕ} (hb : b < m) :
    (∃ s ∈ t, b + s < m ∧ m ≤ a + s) ↔ m - blockStart m t b ≤ a := by
  constructor
  · rintro ⟨s, hs, hbs, has⟩
    have := le_blockStart hs (by omega : s + b < m)
    omega
  · intro h
    exact ⟨_, blockStart_mem h0 hb, by have := blockStart_add_lt h0 hb; omega, by omega⟩

/-! ### Cyclic gaps of a set containing `0` -/

theorem mem_setOf_cyclicGap (h0 : 0 ∈ t) {s : ℕ} (hsm : s < m) :
    m - s ∈ {k : ℕ | 0 < k ∧ (s + k) % m ∈ t} :=
  ⟨by omega, by rw [show s + (m - s) = m by omega, Nat.mod_self]; exact h0⟩

theorem cyclicGap_pos (h0 : 0 ∈ t) {s : ℕ} (hsm : s < m) : 0 < cyclicGap m t s :=
  (Nat.sInf_mem ⟨_, mem_setOf_cyclicGap h0 hsm⟩).1

theorem cyclicGap_le (h0 : 0 ∈ t) {s : ℕ} (hsm : s < m) : cyclicGap m t s ≤ m - s :=
  Nat.sInf_le (mem_setOf_cyclicGap h0 hsm)

theorem add_cyclicGap_mod_mem (h0 : 0 ∈ t) {s : ℕ} (hsm : s < m) :
    (s + cyclicGap m t s) % m ∈ t :=
  (Nat.sInf_mem ⟨_, mem_setOf_cyclicGap h0 hsm⟩).2

theorem add_notMem_of_lt_cyclicGap {s k : ℕ} (hk : 0 < k) (hkg : k < cyclicGap m t s)
    (hskm : s + k < m) : s + k ∉ t := by
  intro hst
  have := Nat.notMem_of_lt_sInf hkg
  exact this ⟨hk, by rwa [Nat.mod_eq_of_lt hskm]⟩

/-- For `0 ∈ t ⊆ range m` and `b < m`, `b` lies at distance at most the cyclic gap below the
block end `m - blockStart m t b`. -/
theorem sub_blockStart_sub_le_cyclicGap (h0 : 0 ∈ t) (ht : t ⊆ range m) {b : ℕ} (hb : b < m) :
    m - blockStart m t b - b ≤ cyclicGap m t (blockStart m t b) := by
  set s := blockStart m t b
  have hs := blockStart_mem h0 hb
  have hsb := blockStart_add_lt h0 hb
  have hsm : s < m := mem_range.mp (ht hs)
  by_contra hlt
  have hg := cyclicGap_pos h0 hsm
  have hmem := add_cyclicGap_mod_mem h0 hsm
  rw [Nat.mod_eq_of_lt (by omega)] at hmem
  have := le_blockStart hmem (by omega : s + cyclicGap m t s + b < m)
  omega

theorem blockStart_sub_sub (h0 : 0 ∈ t) (ht : t ⊆ range m) {s k : ℕ} (hs : s ∈ t)
    (hk : 0 < k) (hkg : k ≤ cyclicGap m t s) : blockStart m t (m - s - k) = s := by
  have hsm : s < m := mem_range.mp (ht hs)
  have hgle := cyclicGap_le h0 hsm
  refine le_antisymm (Finset.sup_le fun s' hs' => ?_) (le_blockStart hs (by omega))
  rw [mem_filter] at hs'
  by_contra hlt
  have hs'm : s' < m := mem_range.mp (ht hs'.1)
  have : s + (s' - s) ∉ t :=
    add_notMem_of_lt_cyclicGap (m := m) (by simp at hlt; omega) (by simp at hlt; omega)
      (by simp at hlt; omega)
  rw [show s + (s' - s) = s' by simp at hlt; omega] at this
  exact this hs'.1

/-- **The block regrouping.** For `0 ∈ t ⊆ {0, …, m-1}` and real `Q`,
`∏_{b < m} (Q^{m - blockStart b} - Q^b) = Q^{m(m-1)/2} ∏_{s ∈ t} [gap_t(s)]`. -/
theorem prod_pow_sub_blockStart (h0 : 0 ∈ t) (ht : t ⊆ range m) (Q : ℝ) :
    ∏ b ∈ range m, (Q ^ (m - blockStart m t b) - Q ^ b) =
      Q ^ (m * (m - 1) / 2) * ∏ s ∈ t, unnormalizedQFactorial Q (cyclicGap m t s) := by
  have hfac : ∀ b ∈ range m, Q ^ (m - blockStart m t b) - Q ^ b =
      Q ^ b * (Q ^ (m - blockStart m t b - b) - 1) := by
    intro b hb
    have := blockStart_add_lt h0 (mem_range.mp hb)
    rw [mul_sub, mul_one, ← pow_add, show b + (m - blockStart m t b - b) =
      m - blockStart m t b by omega]
  rw [prod_congr rfl hfac, prod_mul_distrib, prod_pow_eq_pow_sum, sum_range_id]
  congr 1
  simp only [unnormalizedQFactorial]
  rw [← Finset.prod_sigma t (fun s => Icc 1 (cyclicGap m t s)) (fun x => Q ^ x.2 - 1)]
  refine prod_nbij' (fun b => ⟨blockStart m t b, m - blockStart m t b - b⟩)
    (fun x => m - x.1 - x.2) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro b hb
    have hb' := mem_range.mp hb
    have := blockStart_add_lt h0 hb'
    simp only [mem_sigma, mem_Icc]
    exact ⟨blockStart_mem h0 hb', by omega, sub_blockStart_sub_le_cyclicGap h0 ht hb'⟩
  · rintro ⟨s, k⟩ hx
    simp only [mem_sigma, mem_Icc] at hx
    have hsm : s < m := mem_range.mp (ht hx.1)
    rw [mem_range]
    dsimp only
    omega
  · intro b hb
    have := blockStart_add_lt h0 (mem_range.mp hb)
    dsimp only
    omega
  · rintro ⟨s, k⟩ hx
    simp only [mem_sigma, mem_Icc] at hx
    have hsm : s < m := mem_range.mp (ht hx.1)
    have hgle := cyclicGap_le h0 hsm
    have hbs := blockStart_sub_sub h0 ht hx.1 (by omega) hx.2.2
    dsimp only
    rw [hbs]
    congr 1
    omega

end Langlands.Combinatorics
