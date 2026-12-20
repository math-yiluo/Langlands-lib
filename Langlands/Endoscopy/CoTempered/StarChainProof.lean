import Langlands.Endoscopy.CoTempered.StarCases

/-! # Finite selection in Lemma 7.2.3 -/

namespace Langlands.Endoscopy.CoTempered
open scoped Classical
universe w v

namespace StarChain
variable {W : Type w} [DecidableEq W]

/-- A block above the bottom of the desired chain has these three properties. -/
private def step (φ : Multiset (W × ℕ)) (p : W → ℕ → ℂ) (ρ : W) (n : ℕ) : Prop :=
  φ.count (ρ,n) = 1 ∧ (n = 2 ∨ (ρ,n-2) ∈ φ) ∧ p ρ n ≠ formalValue p ρ (n-2)

omit [DecidableEq W] in
private theorem alternate {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ} {ρ : W} {n : ℕ}
    (sq : ∀ j, (ρ,j) ∈ φ → p ρ j ^ 2 = 1) (hn : (ρ,n) ∈ φ)
    (low : n = 2 ∨ (ρ,n-2) ∈ φ) (ne : p ρ n ≠ formalValue p ρ (n-2)) :
    p ρ n = -formalValue p ρ (n-2) := by
  have h : formalValue p ρ (n-2) ^ 2 = 1 := by
    unfold formalValue
    split
    · simp
    · exact sq _ (low.resolve_left (by omega))
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp ((sq _ hn).trans h.symm)).resolve_left ne

private theorem select (φ : Multiset (W × ℕ)) (p : W → ℕ → ℂ) (ρ : W) (l : ℕ)
    (hl : 2 ≤ l) (mem : (ρ,l) ∈ φ) (sq : ∀ j, (ρ,j) ∈ φ → p ρ j ^ 2 = 1)
    (start : ¬step φ p ρ l) :
    ∃ C : StarChain φ p, C.ρ = ρ ∧ l ≤ C.d ∧ C.d % 2 = l % 2 ∧
      (C.CaseA ∨ C.CaseB ∨ C.CaseC) := by
  let A := (lengths φ ρ).filter fun n => l ≤ n ∧ n % 2 = l % 2
  have ha : ∀ n, n ∈ A ↔ (ρ,n) ∈ φ ∧ l ≤ n ∧ n % 2 = l % 2 := by
    intro n
    rw [Finset.mem_filter, mem_lengths]
  have hla : l ∈ A := (ha l).mpr ⟨mem, le_rfl, rfl⟩
  let B := A.filter fun n => ¬step φ p ρ n
  have hb : B.Nonempty := ⟨l, Finset.mem_filter.mpr ⟨hla,start⟩⟩
  let d := B.max' hb
  let t := A.max' ⟨l,hla⟩
  obtain ⟨hda, bad⟩ := Finset.mem_filter.mp (show d ∈ B from B.max'_mem hb)
  obtain ⟨hd, ld, dp⟩ := (ha d).mp hda
  obtain ⟨ht, _, tp⟩ := (ha t).mp (A.max'_mem _)
  have dt : d ≤ t := Finset.le_max' A d hda
  have above : ∀ n, d < n → n % 2 = d % 2 → (ρ,n) ∈ φ → step φ p ρ n := by
    intro n dn np hn
    by_contra h
    have hm : n ∈ B := Finset.mem_filter.mpr
      ⟨(ha n).mpr ⟨hn, by omega, np.trans dp⟩, h⟩
    exact (not_le.mpr dn) (Finset.le_max' B n hm)
  have present : ∀ n, d ≤ n → n ≤ t → n % 2 = d % 2 → (ρ,n) ∈ φ := by
    intro n dn nt np
    induction k : t - n using Nat.strong_induction_on generalizing n with
    | h k ih =>
      by_cases h : n = t
      · exact h.symm ▸ ht
      have h' : (ρ,n+2) ∈ φ := ih (t - (n+2)) (by omega) (n+2) (by omega)
        (by omega) (by omega) rfl
      have hs := (above (n+2) (by omega) (by omega) h').2.1.resolve_left (by omega)
      simpa only [Nat.add_sub_cancel] using hs
  let C : StarChain φ p := {
    ρ := ρ, d := d, t := t, hd := by omega
    dt := dt, parity := tp.trans dp.symm, mem := present
    single := fun n dn nt np => (above n dn np (present n dn.le nt np)).1
    absent := by
      intro n tn np hn
      have hm : n ∈ A := (ha n).mpr ⟨hn, by omega, np.trans dp⟩
      exact (not_le.mpr tn) (Finset.le_max' A n hm)
    signs := by
      intro n dn nt np
      have hm := present n dn.le nt np
      obtain ⟨_, low, ne⟩ := above n dn np hm
      simpa only [formalValue, ite_eq_right (show n-2 ≠ 0 by omega)] using alternate sq hm low ne }
  refine ⟨C, rfl, ld, dp, ?_⟩
  by_cases low : d = 2 ∨ (ρ,d-2) ∈ φ
  · by_cases eq : p ρ d = formalValue p ρ (d-2)
    · exact .inl (.inr ⟨low, eq⟩)
    have hm : φ.count (ρ,d) ≠ 1 := fun h => bad ⟨h, low, eq⟩
    have hpos : 0 < φ.count (ρ,d) := Multiset.count_pos.mpr hd
    have mult : 1 < φ.count (ρ,d) := by omega
    have opp := alternate sq hd low eq
    rcases Nat.even_or_odd (φ.count (ρ,d)) with he | ho
    · exact .inr (.inr ⟨low, opp, mult, he⟩)
    · exact .inr (.inl ⟨low, opp, mult, ho⟩)
  · exact .inl (.inl low)

end StarChain

/-- A nonvanishing first derivative at a present block suffices to start
selection, even if its multiplicity exceeds one. -/
theorem starChain : StarChainStatement.{w,v} := by
  intro W _ S hS σ p hp ρ l hl hm hfirst
  apply StarChain.select _ _ _ _ hl hm
  · intro n hn
    rw [hp ρ n hn, mul_pow, hS.gen_sq _ _ _ hn, mul_one]
    unfold correction
    split
    · simp
    · rw [neg_sq, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  · rintro ⟨one, low, ne⟩
    have h := mt (hS.deriv_eq_none_iff σ ρ l hl hm).mpr (hfirst one)
    apply ne
    by_cases h₂ : l = 2
    · subst l
      have hgen := (sq_eq_one_iff.mp (hS.gen_sq σ ρ 2 hm)).resolve_right
        (fun he => h (.inr ⟨rfl, he⟩))
      rw [hp _ _ hm, hgen]
      simp [correction, formalValue]
    · have hb := low.resolve_left h₂
      have hgen : S.gen σ ρ l = S.gen σ ρ (l-2) := by
        by_contra hn
        exact h (.inl ⟨by omega, hb, hn⟩)
      have hpar : Even l ↔ Even (l-2) := by rw [Nat.even_iff, Nat.even_iff]; omega
      rw [formalValue, ite_eq_right (show l-2 ≠ 0 by omega), hp _ _ hm, hp _ _ hb, hgen]
      simp only [correction, hpar]

end Langlands.Endoscopy.CoTempered
