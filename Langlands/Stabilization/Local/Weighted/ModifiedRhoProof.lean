import Langlands.Stabilization.Local.Weighted.ModifiedRhoStatement
import Langlands.Stabilization.Local.Weighted.RhoProjection
import Batteries.Tactic.OpenPrivate

/-! # Finite inversion on positive multiples

This file proves `SplitRhoLaws`: the iteration `splitRhoAux` on a finite set of nonzero
roots stabilizes after at most its cardinality many steps, and its value `splitRho`
vanishes off the roots, satisfies the subtraction formula, is the unique solution of the
inversion formula over positive multiples, preserves the root lines and depends at a root
only on its positive multiples and their leading vectors. -/

noncomputable section
open Classical

universe u

namespace Langlands.Stabilization.Local.Weighted

section Multiples

variable {E : Type*} [NormedAddCommGroup E]

theorem ne_zero_of_mem_roots {roots : Finset E} (h0 : (0 : E) ∉ roots) {β : E}
    (hβ : β ∈ roots) : β ≠ 0 := fun h => h0 (h ▸ hβ)

theorem mem_higherMultiples {roots : Finset E} {β γ : E} :
    γ ∈ higherMultiples roots β ↔ γ ∈ roots ∧ ∃ n : ℕ, 1 < n ∧ γ = n • β :=
  Finset.mem_filter

open private mem_positiveMultiples_iff from
  Langlands.Stabilization.Local.Weighted.RhoProjection

theorem mem_positiveMultiples {roots : Finset E} {β γ : E} :
    γ ∈ positiveMultiples roots β ↔ γ ∈ roots ∧ ∃ n : ℕ, 0 < n ∧ γ = n • β :=
  mem_positiveMultiples_iff

theorem self_mem_positiveMultiples {roots : Finset E} {β : E} (hβ : β ∈ roots) :
    β ∈ positiveMultiples roots β :=
  mem_positiveMultiples.mpr ⟨hβ, 1, Nat.one_pos, (one_nsmul β).symm⟩

/-- The higher multiples are the positive multiples `nβ` with `n > 1`. -/
theorem mem_higherMultiples_iff {roots : Finset E} {β γ : E} :
    γ ∈ higherMultiples roots β ↔
      γ ∈ positiveMultiples roots β ∧ ∃ n : ℕ, 1 < n ∧ γ = n • β := by
  rw [mem_higherMultiples, mem_positiveMultiples]
  constructor
  · rintro ⟨h, n, hn, rfl⟩
    exact ⟨⟨h, n, by omega, rfl⟩, n, hn, rfl⟩
  · rintro ⟨⟨h, _⟩, hn⟩
    exact ⟨h, hn⟩

theorem higherMultiples_congr {roots roots' : Finset E} {β : E}
    (h : positiveMultiples roots β = positiveMultiples roots' β) :
    higherMultiples roots β = higherMultiples roots' β := by
  ext γ
  rw [mem_higherMultiples_iff, mem_higherMultiples_iff, h]

/-- For a root `β`, the positive multiples are `β` and the higher multiples. -/
theorem positiveMultiples_eq_insert {roots : Finset E} {β : E} (hβ : β ∈ roots) :
    positiveMultiples roots β = insert β (higherMultiples roots β) := by
  ext γ
  rw [Finset.mem_insert, mem_positiveMultiples, mem_higherMultiples]
  constructor
  · rintro ⟨hγ, n, hn, rfl⟩
    rcases Nat.lt_or_ge 1 n with h | h
    · exact Or.inr ⟨hγ, n, h, rfl⟩
    · obtain rfl : n = 1 := by omega
      exact Or.inl (one_nsmul β)
  · rintro (rfl | ⟨hγ, n, hn, rfl⟩)
    · exact ⟨hβ, 1, Nat.one_pos, (one_nsmul _).symm⟩
    · exact ⟨hγ, n, by omega, rfl⟩

/-- A positive multiple of a positive multiple of `β` is a positive multiple of `β`. -/
theorem mem_positiveMultiples_of_nsmul {roots : Finset E} {β δ : E} {n : ℕ} (hn : 0 < n)
    (hδ : δ ∈ positiveMultiples roots (n • β)) : δ ∈ positiveMultiples roots β := by
  obtain ⟨hδr, m, hm, rfl⟩ := mem_positiveMultiples.mp hδ
  exact mem_positiveMultiples.mpr ⟨hδr, m * n, Nat.mul_pos hm hn, smul_smul m n β⟩

theorem positiveMultiples_nsmul_subset {roots roots' : Finset E} {β : E} {n : ℕ} (hn : 0 < n)
    (h : positiveMultiples roots β ⊆ positiveMultiples roots' β) :
    positiveMultiples roots (n • β) ⊆ positiveMultiples roots' (n • β) := by
  intro δ hδ
  have h1 := h (mem_positiveMultiples_of_nsmul hn hδ)
  exact mem_positiveMultiples.mpr
    ⟨(mem_positiveMultiples.mp h1).1, (mem_positiveMultiples.mp hδ).2⟩

/-- Two root sets with the same positive multiples of `β` have the same positive multiples
of every `nβ`, `n > 0`. -/
theorem positiveMultiples_nsmul_eq {roots roots' : Finset E} {β : E} {n : ℕ} (hn : 0 < n)
    (h : positiveMultiples roots β = positiveMultiples roots' β) :
    positiveMultiples roots (n • β) = positiveMultiples roots' (n • β) :=
  Finset.Subset.antisymm (positiveMultiples_nsmul_subset hn h.subset)
    (positiveMultiples_nsmul_subset hn h.symm.subset)

/-- The number of roots of norm strictly larger than that of `β`. -/
def largerNormCount (roots : Finset E) (β : E) : ℕ :=
  (roots.filter fun δ => ‖β‖ < ‖δ‖).card

theorem largerNormCount_lt_card {roots : Finset E} {β : E} (hβ : β ∈ roots) :
    largerNormCount roots β < roots.card :=
  Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨β, hβ, lt_irrefl _⟩)

theorem splitRhoAux_of_not_mem {roots : Finset E} {c : E → E} {β : E} (hβ : β ∉ roots) :
    ∀ k, splitRhoAux roots c k β = 0
  | 0 => by simp [splitRhoAux]
  | k + 1 => by simp [splitRhoAux, hβ]

theorem splitRhoAux_succ_of_mem {roots : Finset E} {c : E → E} {β : E} (hβ : β ∈ roots)
    (k : ℕ) : splitRhoAux roots c (k + 1) β =
      c β - ∑ γ ∈ higherMultiples roots β, splitRhoAux roots c k γ := by
  simp only [splitRhoAux, hβ, ↓reduceIte]

theorem splitRho_of_not_mem {roots : Finset E} {c : E → E} {β : E} (hβ : β ∉ roots) :
    splitRho roots c β = 0 :=
  splitRhoAux_of_not_mem hβ _

/-- Each iterate at a root depends only on its positive multiples and their leading
vectors. -/
theorem splitRhoAux_congr {roots roots' : Finset E} {c c' : E → E} :
    ∀ k β, β ∈ roots → positiveMultiples roots β = positiveMultiples roots' β →
      (∀ γ ∈ positiveMultiples roots β, c γ = c' γ) →
      splitRhoAux roots c k β = splitRhoAux roots' c' k β := by
  intro k
  induction k with
  | zero => intro β _ _ _; simp [splitRhoAux]
  | succ k ih =>
    intro β hβ hPM hc
    have hβPM : β ∈ positiveMultiples roots β := self_mem_positiveMultiples hβ
    have hβPM' : β ∈ positiveMultiples roots' β := hPM ▸ hβPM
    have hβ' : β ∈ roots' := (mem_positiveMultiples.mp hβPM').1
    rw [splitRhoAux_succ_of_mem hβ, splitRhoAux_succ_of_mem hβ', hc β hβPM]
    congr 1
    refine Finset.sum_congr (higherMultiples_congr hPM) fun γ hγ => ?_
    rw [← higherMultiples_congr hPM] at hγ
    obtain ⟨hγr, n, hn, rfl⟩ := mem_higherMultiples.mp hγ
    exact ih _ hγr (positiveMultiples_nsmul_eq (by omega) hPM)
      (fun δ hδ => hc δ (mem_positiveMultiples_of_nsmul (by omega) hδ))

end Multiples

section Norms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A multiple `n • β` with `n > 1` of a nonzero vector has strictly larger norm. -/
theorem norm_lt_norm_nsmul {β : E} (hβ : β ≠ 0) {n : ℕ} (hn : 1 < n) : ‖β‖ < ‖n • β‖ := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]
  have h0 : 0 < ‖β‖ := norm_pos_iff.mpr hβ
  have h1 : (1 : ℝ) < n := by exact_mod_cast hn
  nlinarith

theorem not_mem_higherMultiples_self {roots : Finset E} {β : E} (hβ : β ≠ 0) :
    β ∉ higherMultiples roots β := by
  intro h
  obtain ⟨_, n, hn, hβn⟩ := mem_higherMultiples.mp h
  have h1 := norm_lt_norm_nsmul hβ hn
  rw [← hβn] at h1
  exact lt_irrefl _ h1

theorem sum_positiveMultiples {roots : Finset E} {β : E} (hβ : β ∈ roots) (hβ0 : β ≠ 0)
    (f : E → E) :
    ∑ γ ∈ positiveMultiples roots β, f γ = f β + ∑ γ ∈ higherMultiples roots β, f γ := by
  rw [positiveMultiples_eq_insert hβ, Finset.sum_insert (not_mem_higherMultiples_self hβ0)]

/-- Passing to a higher multiple of a nonzero vector decreases `largerNormCount`. -/
theorem largerNormCount_lt {roots : Finset E} {β γ : E} (hβ : β ≠ 0)
    (hγ : γ ∈ higherMultiples roots β) :
    largerNormCount roots γ < largerNormCount roots β := by
  obtain ⟨hγr, n, hn, rfl⟩ := mem_higherMultiples.mp hγ
  have hlt := norm_lt_norm_nsmul hβ hn
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨n • β, Finset.mem_filter.mpr ⟨hγr, hlt⟩,
      fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩
  · intro δ hδ
    rw [Finset.mem_filter] at hδ ⊢
    exact ⟨hδ.1, hlt.trans hδ.2⟩

/-- Once the number of steps exceeds `largerNormCount roots β`, the iteration at `β`
no longer changes. -/
theorem splitRhoAux_stable {roots : Finset E} (h0 : (0 : E) ∉ roots) (c : E → E) :
    ∀ n β, (β ∈ roots → largerNormCount roots β < n) → ∀ k, n ≤ k →
      splitRhoAux roots c k β = splitRhoAux roots c n β := by
  intro n
  induction n with
  | zero =>
    intro β hβ k _
    by_cases hb : β ∈ roots
    · exact absurd (hβ hb) (Nat.not_lt_zero _)
    · rw [splitRhoAux_of_not_mem hb, splitRhoAux_of_not_mem hb]
  | succ n ih =>
    intro β hβ k hk
    by_cases hb : β ∈ roots
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [splitRhoAux_succ_of_mem hb, splitRhoAux_succ_of_mem hb]
      congr 1
      refine Finset.sum_congr rfl fun γ hγ => ?_
      have h1 := largerNormCount_lt (ne_zero_of_mem_roots h0 hb) hγ
      have h2 := hβ hb
      exact ih γ (fun _ => by omega) j (by omega)
    · rw [splitRhoAux_of_not_mem hb, splitRhoAux_of_not_mem hb]

theorem splitRhoAux_eq_splitRho {roots : Finset E} (h0 : (0 : E) ∉ roots) (c : E → E)
    {k : ℕ} (hk : roots.card ≤ k) : splitRhoAux roots c k = splitRho roots c := by
  funext β
  exact splitRhoAux_stable h0 c roots.card β (fun hb => largerNormCount_lt_card hb) k hk

theorem splitRho_of_mem {roots : Finset E} (h0 : (0 : E) ∉ roots) (c : E → E) {β : E}
    (hβ : β ∈ roots) :
    splitRho roots c β = c β - ∑ γ ∈ higherMultiples roots β, splitRho roots c γ := by
  have h := splitRhoAux_eq_splitRho h0 c (Nat.le_succ roots.card)
  calc splitRho roots c β = splitRhoAux roots c (roots.card + 1) β := by rw [h]
    _ = c β - ∑ γ ∈ higherMultiples roots β, splitRhoAux roots c roots.card γ :=
      splitRhoAux_succ_of_mem hβ _
    _ = c β - ∑ γ ∈ higherMultiples roots β, splitRho roots c γ := rfl

theorem sum_positiveMultiples_splitRho {roots : Finset E} (h0 : (0 : E) ∉ roots)
    (c : E → E) {β : E} (hβ : β ∈ roots) :
    ∑ γ ∈ positiveMultiples roots β, splitRho roots c γ = c β := by
  rw [sum_positiveMultiples hβ (ne_zero_of_mem_roots h0 hβ), splitRho_of_mem h0 c hβ,
    sub_add_cancel]

/-- The sums over positive multiples determine a function on the roots. -/
theorem eq_splitRho_of_sum {roots : Finset E} (h0 : (0 : E) ∉ roots) (c f : E → E)
    (hf : ∀ β ∈ roots, ∑ γ ∈ positiveMultiples roots β, f γ = c β) :
    ∀ n, ∀ β ∈ roots, largerNormCount roots β < n → f β = splitRho roots c β := by
  intro n
  induction n with
  | zero => intro β _ h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro β hβ hn
    have hβ0 := ne_zero_of_mem_roots h0 hβ
    have hfβ : f β = c β - ∑ γ ∈ higherMultiples roots β, f γ := by
      rw [← hf β hβ, sum_positiveMultiples hβ hβ0, add_sub_cancel_right]
    rw [hfβ, splitRho_of_mem h0 c hβ]
    congr 1
    refine Finset.sum_congr rfl fun γ hγ => ?_
    have h1 := largerNormCount_lt hβ0 hγ
    exact ih γ (mem_higherMultiples.mp hγ).1 (by omega)

/-- If each leading vector lies on the line of its root, so does every iterate. -/
theorem splitRhoAux_mem_span {roots : Finset E} {c : E → E}
    (hc : ∀ β ∈ roots, c β ∈ Submodule.span ℝ {β}) :
    ∀ k β, splitRhoAux roots c k β ∈ Submodule.span ℝ {β} := by
  intro k
  induction k with
  | zero => intro β; simp [splitRhoAux]
  | succ k ih =>
    intro β
    by_cases hβ : β ∈ roots
    · rw [splitRhoAux_succ_of_mem hβ]
      refine Submodule.sub_mem _ (hc β hβ) (Submodule.sum_mem _ fun γ hγ => ?_)
      obtain ⟨_, n, _, rfl⟩ := mem_higherMultiples.mp hγ
      exact (Submodule.span_singleton_le_iff_mem _ _).mpr
        (nsmul_mem (Submodule.mem_span_singleton_self β) n) (ih _)
    · rw [splitRhoAux_of_not_mem hβ]
      exact Submodule.zero_mem _

/-- The value at a root depends only on its positive multiples and their leading
vectors. -/
theorem splitRho_congr {roots roots' : Finset E} {c c' : E → E} (h0 : (0 : E) ∉ roots)
    (h0' : (0 : E) ∉ roots') {β : E} (hβ : β ∈ roots)
    (hPM : positiveMultiples roots β = positiveMultiples roots' β)
    (hc : ∀ γ ∈ positiveMultiples roots β, c γ = c' γ) :
    splitRho roots c β = splitRho roots' c' β := by
  rw [← splitRhoAux_eq_splitRho h0 c (le_max_left roots.card roots'.card),
    ← splitRhoAux_eq_splitRho h0' c' (le_max_right roots.card roots'.card)]
  exact splitRhoAux_congr _ β hβ hPM hc

end Norms

/-- Finite inversion and locality on the split centre, MW II.1.4. -/
theorem splitRhoLaws : SplitRhoLaws.{u} := by
  intro E _ _ _ roots c h0 ρ
  refine ⟨fun k hk => splitRhoAux_eq_splitRho h0 c hk, fun β hβ => splitRho_of_not_mem hβ,
    fun β hβ => splitRho_of_mem h0 c hβ, fun β hβ => sum_positiveMultiples_splitRho h0 c hβ,
    fun f hf β hβ => eq_splitRho_of_sum h0 c f hf _ β hβ (largerNormCount_lt_card hβ),
    fun hc β => ?_, fun roots' c' h0' β hβ hPM hc => splitRho_congr h0 h0' hβ hPM hc⟩
  have hspan : ∀ β ∈ roots, c β ∈ Submodule.span ℝ {β} := fun β hβ => by
    obtain ⟨t, ht⟩ := hc β hβ
    exact Submodule.mem_span_singleton.mpr ⟨t, ht.symm⟩
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (splitRhoAux_mem_span hspan roots.card β)
  exact ⟨t, ht.symm⟩

end Langlands.Stabilization.Local.Weighted
