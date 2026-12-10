import Langlands.Representation.RealReductive.DiracWeightInequalityStatement
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Proof of the weight inequality for the Dirac inequality on `GL_n(ℂ)`

`diracWeightInequality` proves `DiracWeightInequalityStatement`. The vector
`v = dom(η - ρ) + ρ` is majorized by `2λ`: every initial partial sum of `v` is at most that
of `2λ`, by at least `1` at an initial segment that `x` does not preserve, and the total sums
agree. Since `v` is decreasing and the entries of `2λ` decrease by at least `4`, Abel
summation gives `‖v‖² < ‖2λ‖²` (`WeightInequality.sum_sq_lt_of_partialSums`). The partial
sum bound counts lower pairs (`WeightInequality.lowerPairs`) of the index sets involved.
-/

noncomputable section

namespace Langlands.RealReductive.Dirac

open Finset

set_option autoImplicit false

namespace WeightInequality

variable {n : ℕ}

/-! ## Initial segments and lower pairs -/

/-- The initial segment `{p | p < k}` of `Fin n`. -/
def seg (n k : ℕ) : Finset (Fin n) :=
  univ.filter (fun p : Fin n => (p : ℕ) < k)

theorem mem_seg {k : ℕ} {p : Fin n} : p ∈ seg n k ↔ (p : ℕ) < k := by
  simp [seg]

/-- The number of pairs `a < b` with `a ∉ J` and `b ∈ J`. -/
def lowerPairs (J : Finset (Fin n)) : ℕ :=
  ∑ b ∈ J, (Iio b \ J).card

theorem lowerPairs_insert (a : Fin n) (s : Finset (Fin n)) (h : ∀ x ∈ s, x < a) :
    lowerPairs (insert a s) = lowerPairs s + (Iio a \ s).card := by
  have ha : a ∉ s := fun hs => lt_irrefl a (h a hs)
  unfold lowerPairs
  rw [sum_insert ha, add_comm]
  congr 1
  · apply sum_congr rfl
    intro b hb
    congr 1
    ext c
    simp only [mem_sdiff, mem_Iio, mem_insert, not_or]
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, fun hca => by subst hca; exact lt_asymm h1 (h b hb), h3⟩
  · congr 1
    ext c
    simp only [mem_sdiff, mem_Iio, mem_insert, not_or]
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, ne_of_lt h1, h3⟩

/-- `∑_{j ∈ J} j = (0 + 1 + ⋯ + (|J| - 1)) + lowerPairs J`. -/
theorem sum_val_eq (J : Finset (Fin n)) :
    ∑ j ∈ J, (j : ℕ) = (∑ t ∈ range J.card, t) + lowerPairs J := by
  induction J using Finset.induction_on_max with
  | empty => simp [lowerPairs]
  | insert a s h ih =>
    have ha : a ∉ s := fun hs => lt_irrefl a (h a hs)
    have hsub : s ⊆ Iio a := fun x hx => mem_Iio.mpr (h x hx)
    have hcard : (Iio a \ s).card = (a : ℕ) - s.card := by
      rw [card_sdiff_of_subset hsub, Fin.card_Iio]
    have hle : s.card ≤ (a : ℕ) := by
      have := card_le_card hsub
      rwa [Fin.card_Iio] at this
    rw [sum_insert ha, card_insert_of_notMem ha, sum_range_succ, lowerPairs_insert a s h, ih,
      hcard]
    omega

theorem card_seg {k : ℕ} (hk : k ≤ n) : (seg n k).card = k := by
  rcases Nat.lt_or_ge k n with h | h
  · have : seg n k = Iio (⟨k, h⟩ : Fin n) := by
      ext p; simp [seg, Fin.lt_def]
    rw [this, Fin.card_Iio]
  · have hkn : k = n := le_antisymm hk h
    subst hkn
    have : seg k k = univ := by ext p; simp [seg]
    rw [this, card_univ, Fintype.card_fin]

theorem lowerPairs_seg (k : ℕ) : lowerPairs (seg n k) = 0 := by
  unfold lowerPairs
  apply sum_eq_zero
  intro b hb
  rw [card_eq_zero, sdiff_eq_empty_iff_subset]
  intro c hc
  rw [mem_seg] at hb ⊢
  have := mem_Iio.mp hc
  exact lt_trans (Fin.lt_def.mp this) hb

theorem sum_val_seg {k : ℕ} (hk : k ≤ n) :
    ∑ p ∈ seg n k, (p : ℕ) = ∑ t ∈ range k, t := by
  rw [sum_val_eq, lowerPairs_seg, card_seg hk, add_zero]

/-- A subset of `Fin n` with `k` elements and no lower pair is the initial segment. -/
theorem eq_seg_of_lowerPairs_eq_zero {k : ℕ} (hk : k ≤ n) (J : Finset (Fin n))
    (hJ : J.card = k) (h0 : lowerPairs J = 0) : J = seg n k := by
  have hlow : ∀ b ∈ J, Iio b ⊆ J := by
    intro b hb
    have := (sum_eq_zero_iff.mp h0) b hb
    rwa [card_eq_zero, sdiff_eq_empty_iff_subset] at this
  have hsub : J ⊆ seg n k := by
    intro b hb
    rw [mem_seg]
    by_contra hbk
    have h1 : insert b (Iio b) ⊆ J := insert_subset hb (hlow b hb)
    have h2 := card_le_card h1
    rw [card_insert_of_notMem (by simp), Fin.card_Iio, hJ] at h2
    omega
  exact eq_of_subset_of_card_le hsub (by rw [card_seg hk, hJ])

/-! ## Sums over sets of a fixed size -/

/-- For an antitone `f`, the sum of `f` over a `k`-element set is at most its sum over the
initial segment of length `k`. -/
theorem sum_le_sum_seg (f : Fin n → ℝ) (hf : Antitone f) (J : Finset (Fin n)) :
    ∑ j ∈ J, f j ≤ ∑ p ∈ seg n J.card, f p := by
  set k := J.card with hkdef
  have hk : k ≤ n := by
    have := card_le_univ J
    rwa [Fintype.card_fin] at this
  set R := seg n k
  have hR : R.card = k := card_seg hk
  have hsplitJ : ∑ j ∈ J, f j = ∑ j ∈ J \ R, f j + ∑ j ∈ J ∩ R, f j := by
    rw [← sum_union (disjoint_sdiff_inter J R), sdiff_union_inter]
  have hsplitR : ∑ p ∈ R, f p = ∑ p ∈ R \ J, f p + ∑ p ∈ R ∩ J, f p := by
    rw [← sum_union (disjoint_sdiff_inter R J), sdiff_union_inter]
  have hcard : (J \ R).card = (R \ J).card := by
    have h1 := card_sdiff_add_card_inter J R
    have h2 := card_sdiff_add_card_inter R J
    rw [inter_comm] at h2
    omega
  rw [hsplitJ, hsplitR, inter_comm R J]
  gcongr ?_ + _
  -- every element of `R \ J` lies below every element of `J \ R`
  rcases (J \ R).eq_empty_or_nonempty with hE | hne
  · rw [hE, sum_empty]
    have : R \ J = ∅ := by
      rw [← card_eq_zero, ← hcard, hE, card_empty]
    rw [this, sum_empty]
  · obtain ⟨b0, hb0⟩ := hne
    have hb0k : k ≤ (b0 : ℕ) := by
      have := (mem_sdiff.mp hb0).2
      rw [mem_seg] at this
      omega
    have hkpos : 0 < k := by
      have : 0 < (R \ J).card := by rw [← hcard]; exact card_pos.mpr ⟨b0, hb0⟩
      have := card_le_card (sdiff_subset (s := R) (t := J))
      omega
    set c : Fin n := ⟨k - 1, by omega⟩
    have hupper : ∀ j ∈ J \ R, f j ≤ f c := by
      intro j hj
      apply hf
      have := (mem_sdiff.mp hj).2
      rw [mem_seg] at this
      rw [Fin.le_def]
      simp only [c]
      omega
    have hlower : ∀ p ∈ R \ J, f c ≤ f p := by
      intro p hp
      apply hf
      have := (mem_sdiff.mp hp).1
      rw [mem_seg] at this
      rw [Fin.le_def]
      simp only [c]
      omega
    calc ∑ j ∈ J \ R, f j ≤ ∑ _j ∈ J \ R, f c := sum_le_sum hupper
      _ = (J \ R).card * f c := by rw [sum_const, nsmul_eq_mul]
      _ = (R \ J).card * f c := by rw [hcard]
      _ = ∑ _p ∈ R \ J, f c := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ R \ J, f p := sum_le_sum hlower

/-! ## Abel summation -/

theorem abel_sum (d s : ℕ → ℝ) (m : ℕ) :
    ∑ p ∈ range (m + 1), d p * s p =
      (∑ q ∈ range (m + 1), d q) * s m +
        ∑ p ∈ range m, (∑ q ∈ range (p + 1), d q) * (s p - s (p + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ (fun p => d p * s p), ih, sum_range_succ (fun p => _ * (s p - s (p + 1))),
      sum_range_succ d (m + 1)]
    ring

/-- The extension of `f : Fin n → ℝ` by zero to `ℕ`. -/
def ext (f : Fin n → ℝ) (p : ℕ) : ℝ :=
  if h : p < n then f ⟨p, h⟩ else 0

theorem sum_univ_eq_sum_range_ext (f : Fin n → ℝ) :
    ∑ p, f p = ∑ p ∈ range n, ext f p := by
  rw [← Fin.sum_univ_eq_sum_range (ext f) n]
  apply sum_congr rfl
  intro p _
  simp [ext, p.isLt]

theorem sum_seg_eq_sum_range_ext (f : Fin n → ℝ) {k : ℕ} (hk : k ≤ n) :
    ∑ p ∈ seg n k, f p = ∑ p ∈ range k, ext f p := by
  rw [seg, sum_filter, sum_univ_eq_sum_range_ext (fun p => if (p : ℕ) < k then f p else 0)]
  rw [← sum_range_add_sum_Ico _ hk]
  have h2 : ∑ p ∈ Ico k n, ext (fun p : Fin n => if (p : ℕ) < k then f p else 0) p = 0 := by
    apply sum_eq_zero
    intro p hp
    have := mem_Ico.mp hp
    simp [ext, this.2, show ¬ p < k by omega]
  rw [h2, add_zero]
  apply sum_congr rfl
  intro p hp
  have := mem_range.mp hp
  simp [ext, this, show p < n by omega]

/-- **Strict Schur convexity of the square norm.** Let `v` be antitone and let consecutive
entries of `b` decrease by at least `4`. If every initial partial sum of `v` is at most that
of `b`, the total sums agree, and some initial partial sum of `v` is smaller by at least `1`,
then `∑ v² < ∑ b²`. -/
theorem sum_sq_lt_of_partialSums (b v : Fin n → ℝ) (hv : Antitone v)
    (hb : ∀ p q : Fin n, (q : ℕ) = p + 1 → b q + 4 ≤ b p)
    (hle : ∀ k ≤ n, ∑ p ∈ seg n k, v p ≤ ∑ p ∈ seg n k, b p)
    (htot : ∑ p, v p = ∑ p, b p)
    (k0 : ℕ) (hk0 : k0 ≤ n) (hlt : ∑ p ∈ seg n k0, v p + 1 ≤ ∑ p ∈ seg n k0, b p) :
    ∑ p, v p ^ 2 < ∑ p, b p ^ 2 := by
  -- `n ≥ 1`
  have hk0pos : 0 < k0 := by
    rcases Nat.eq_zero_or_pos k0 with h | h
    · subst h
      have : seg n 0 = ∅ := by ext p; simp [seg]
      rw [this, sum_empty, sum_empty] at hlt
      linarith
    · exact h
  have hk0lt : k0 < n := by
    rcases Nat.lt_or_ge k0 n with h | h
    · exact h
    · have hkn : k0 = n := le_antisymm hk0 h
      subst hkn
      have : seg k0 k0 = univ := by ext p; simp [seg]
      rw [this, htot] at hlt
      linarith
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set d : Fin (m + 1) → ℝ := fun p => b p - v p
  set s : Fin (m + 1) → ℝ := fun p => b p + v p
  have hdiff : ∑ p, b p ^ 2 - ∑ p, v p ^ 2 = ∑ p, d p * s p := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    simp only [d, s]
    ring
  have hC : ∀ k ≤ m + 1, ∑ q ∈ range k, ext d q = ∑ p ∈ seg (m + 1) k, b p -
      ∑ p ∈ seg (m + 1) k, v p := by
    intro k hk
    rw [← sum_seg_eq_sum_range_ext d hk, ← sum_sub_distrib]
  have hS : ∀ p < m, ext s p - ext s (p + 1) ≥ 4 := by
    intro p hp
    have h1 : p < m + 1 := by omega
    have h2 : p + 1 < m + 1 := by omega
    simp only [ext, h1, h2, dite_true, s]
    have hbq := hb ⟨p, h1⟩ ⟨p + 1, h2⟩ rfl
    have hvq := hv (show (⟨p, h1⟩ : Fin (m + 1)) ≤ ⟨p + 1, h2⟩ by rw [Fin.le_def]; simp)
    linarith
  have hmain : ∑ p ∈ range (m + 1), ext d p * ext s p =
      ∑ p ∈ range m, (∑ q ∈ range (p + 1), ext d q) * (ext s p - ext s (p + 1)) := by
    rw [abel_sum, hC (m + 1) le_rfl]
    have : seg (m + 1) (m + 1) = univ := by
      ext p; simp only [seg, mem_filter, mem_univ, true_and, iff_true]; exact p.isLt
    rw [this, htot, sub_self, zero_mul, zero_add]
  have hds : ∑ p, d p * s p = ∑ p ∈ range (m + 1), ext d p * ext s p := by
    rw [← Fin.sum_univ_eq_sum_range (fun p => ext d p * ext s p) (m + 1)]
    apply sum_congr rfl
    intro p _
    simp [ext, p.isLt]
  have hterm : ∀ p ∈ range m,
      0 ≤ (∑ q ∈ range (p + 1), ext d q) * (ext s p - ext s (p + 1)) := by
    intro p hp
    have hp' := mem_range.mp hp
    apply mul_nonneg
    · rw [hC (p + 1) (by omega)]
      linarith [hle (p + 1) (by omega)]
    · linarith [hS p hp']
  have hpos : 4 ≤ (∑ q ∈ range (k0 - 1 + 1), ext d q) *
      (ext s (k0 - 1) - ext s (k0 - 1 + 1)) := by
    have e : k0 - 1 + 1 = k0 := by omega
    rw [e, hC k0 hk0]
    have h4 := hS (k0 - 1) (by omega)
    rw [e] at h4
    have h1 : 1 ≤ ∑ p ∈ seg (m + 1) k0, b p - ∑ p ∈ seg (m + 1) k0, v p := by linarith
    nlinarith
  have hsum := single_le_sum hterm (mem_range.mpr (show k0 - 1 < m by omega))
  linarith [hdiff, hds, hmain]

/-! ## The weight inequality -/

theorem glRho_sub (p q : Fin n) : glRho n p - glRho n q = (q : ℝ) - (p : ℝ) := by
  simp only [glRho]; ring

end WeightInequality

open WeightInequality

/-- Proof of `DiracWeightInequalityStatement`. -/
theorem diracWeightInequality : DiracWeightInequalityStatement := by
  intro n lam hgap x hx σ τ hσ hτ
  -- basic consequences of the gap hypothesis
  have hstrict : ∀ i j : Fin n, i < j → lam j < lam i := by
    intro i j hij
    have := hgap i j hij
    have hij' : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    linarith
  have hanti : StrictAnti lam := fun i j hij => hstrict i j hij
  set f : Fin n → ℝ := fun p => lam p + 2 * (p : ℝ) with hfdef
  have hf : Antitone f := by
    intro i j hij
    rcases eq_or_lt_of_le hij with h | h
    · rw [h]
    · have := hgap i j h
      simp only [f]
      linarith
  set μ : Fin n → ℝ := fun i => lam i + lam (x i) with hμdef
  set v : Fin n → ℝ := fun p => μ (σ (τ p)) - glRho n (τ p) + glRho n p with hvdef
  set b : Fin n → ℝ := fun p => 2 * lam p with hbdef
  -- the key bound on initial partial sums
  have hkey : ∀ k ≤ n, ∃ I : Finset (Fin n), I.card = k ∧
      ∑ p ∈ seg n k, v p + (lowerPairs I + lowerPairs (I.map x.toEmbedding) : ℕ) ≤
        ∑ p ∈ seg n k, b p := by
    intro k hk
    set R := seg n k
    have hR : R.card = k := card_seg hk
    set P := R.map τ.toEmbedding
    set I := P.map σ.toEmbedding
    have hP : P.card = k := by simp [P, hR]
    have hI : I.card = k := by simp [I, hP]
    refine ⟨I, hI, ?_⟩
    -- the sum of `v` over `R`
    have hv1 : ∑ p ∈ R, v p = ∑ i ∈ I, μ i + ((∑ q ∈ P, (q : ℕ) : ℕ) : ℝ) -
        ((∑ p ∈ R, (p : ℕ) : ℕ) : ℝ) := by
      have e1 : ∑ p ∈ R, v p = ∑ p ∈ R, μ (σ (τ p)) - ∑ p ∈ R, glRho n (τ p) +
          ∑ p ∈ R, glRho n p := by
        simp only [v]; rw [sum_add_distrib, sum_sub_distrib]
      have e2 : ∑ p ∈ R, μ (σ (τ p)) = ∑ i ∈ I, μ i := by
        simp [I, P, sum_map]
      have e3 : ∑ p ∈ R, glRho n (τ p) = ∑ q ∈ P, glRho n q := by
        simp [P, sum_map]
      have e4 : ∑ p ∈ R, glRho n p - ∑ q ∈ P, glRho n q =
          ((∑ q ∈ P, (q : ℕ) : ℕ) : ℝ) - ((∑ p ∈ R, (p : ℕ) : ℕ) : ℝ) := by
        simp only [glRho, sum_sub_distrib, sum_const, hR, hP, Nat.cast_sum]
        ring
      rw [e1, e2, e3]
      linarith
    -- index sums in terms of lower pairs
    have hEP := sum_val_eq P
    have hER : ∑ p ∈ R, (p : ℕ) = ∑ t ∈ range k, t := sum_val_seg hk
    rw [hP] at hEP
    -- bound for the lam-sums over `I` and `x I`
    have hlamJ : ∀ J : Finset (Fin n), J.card = k →
        ∑ j ∈ J, lam j + 2 * (lowerPairs J : ℝ) ≤ ∑ p ∈ R, lam p := by
      intro J hJ
      have h1 := sum_le_sum_seg f hf J
      rw [hJ] at h1
      have hEJ := sum_val_eq J
      rw [hJ] at hEJ
      simp only [f, sum_add_distrib, ← mul_sum] at h1
      have c1 : (∑ j ∈ J, (j : ℝ)) = ((∑ t ∈ range k, t : ℕ) : ℝ) + (lowerPairs J : ℝ) := by
        rw [← Nat.cast_add, ← hEJ, Nat.cast_sum]
      have c2 : (∑ p ∈ R, (p : ℝ)) = ((∑ t ∈ range k, t : ℕ) : ℝ) := by
        rw [← hER, Nat.cast_sum]
      rw [c1] at h1
      rw [c2] at h1
      linarith
    have hxI : (I.map x.toEmbedding).card = k := by simp [hI]
    have hμI : ∑ i ∈ I, μ i = ∑ i ∈ I, lam i + ∑ j ∈ I.map x.toEmbedding, lam j := by
      simp only [μ, sum_add_distrib, sum_map]
      rfl
    -- lower pairs of `P` are bounded by those of `I` and `x I`
    have hpairs : lowerPairs P ≤ lowerPairs I + lowerPairs (I.map x.toEmbedding) := by
      set A : Fin n → Finset (Fin n) := fun i => (univ.filter (fun j => μ i ≤ μ j)) \ I
      have step1 : ∀ q ∈ P, (Iio q \ P).card ≤ (A (σ q)).card := by
        intro q _
        apply card_le_card_of_injOn (fun j => σ j)
        · intro j hj
          have hj' := mem_sdiff.mp (mem_coe.mp hj)
          simp only [A, mem_coe, mem_sdiff, mem_filter, mem_univ, true_and]
          refine ⟨?_, ?_⟩
          · exact hσ (le_of_lt (mem_Iio.mp hj'.1))
          · intro hmem
            apply hj'.2
            simpa [I] using hmem
        · intro a _ c _ h
          exact σ.injective h
      have step3 : ∀ i ∈ I, (A i).card ≤ (Iio i \ I).card +
          (Iio (x i) \ I.map x.toEmbedding).card := by
        intro i hi
        set B : Finset (Fin n) := (univ.filter (fun j => x j < x i)) \ I
        have hsub : A i ⊆ (Iio i \ I) ∪ B := by
          intro j hj
          simp only [A, mem_sdiff, mem_filter, mem_univ, true_and] at hj
          rcases lt_trichotomy j i with hji | hji | hji
          · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_Iio.mpr hji, hj.2⟩)
          · exact absurd (hji ▸ hi) hj.2
          · apply mem_union_right
            simp only [B, mem_sdiff, mem_filter, mem_univ, true_and]
            refine ⟨?_, hj.2⟩
            by_contra hc
            push Not at hc
            have h1 := hstrict i j hji
            have h2 := hanti.antitone hc
            have h3 := hj.1
            simp only [μ] at h3
            linarith
        have hB : B.card ≤ (Iio (x i) \ I.map x.toEmbedding).card := by
          apply card_le_card_of_injOn (fun j => x j)
          · intro j hj
            have hj' := mem_coe.mp hj
            simp only [B, mem_sdiff, mem_filter, mem_univ, true_and] at hj'
            simp only [mem_coe, mem_sdiff, mem_Iio]
            refine ⟨hj'.1, ?_⟩
            rw [mem_map_equiv]
            simpa using hj'.2
          · intro a _ c _ h
            exact x.injective h
        calc (A i).card ≤ ((Iio i \ I) ∪ B).card := card_le_card hsub
          _ ≤ (Iio i \ I).card + B.card := card_union_le _ _
          _ ≤ _ := by omega
      calc lowerPairs P = ∑ q ∈ P, (Iio q \ P).card := rfl
        _ ≤ ∑ q ∈ P, (A (σ q)).card := sum_le_sum step1
        _ = ∑ i ∈ I, (A i).card := by simp [I, sum_map]
        _ ≤ ∑ i ∈ I, ((Iio i \ I).card + (Iio (x i) \ I.map x.toEmbedding).card) :=
          sum_le_sum step3
        _ = lowerPairs I + lowerPairs (I.map x.toEmbedding) := by
          rw [sum_add_distrib]
          congr 1
          simp [lowerPairs, sum_map]
    have hpairsR : ((lowerPairs P : ℕ) : ℝ) ≤ (lowerPairs I : ℝ) +
        (lowerPairs (I.map x.toEmbedding) : ℝ) := by exact_mod_cast hpairs
    have hbR : ∑ p ∈ R, b p = 2 * ∑ p ∈ R, lam p := by simp [b, mul_sum]
    have hq : ((∑ q ∈ P, (q : ℕ) : ℕ) : ℝ) - ((∑ p ∈ R, (p : ℕ) : ℕ) : ℝ) =
        (lowerPairs P : ℝ) := by
      rw [hEP, hER, Nat.cast_add]; ring
    have := hlamJ I hI
    have := hlamJ _ hxI
    push_cast
    rw [hbR, hv1, hμI]
    linarith
  -- the total sums agree
  have htot : ∑ p, v p = ∑ p, b p := by
    have e1 : ∑ p, v p = ∑ p, μ (σ (τ p)) - ∑ p, glRho n (τ p) + ∑ p, glRho n p := by
      simp only [v]; rw [sum_add_distrib, sum_sub_distrib]
    have e2 : ∑ p, μ (σ (τ p)) = ∑ i, μ i := Equiv.sum_comp (τ.trans σ) μ
    have e3 : ∑ p, glRho n (τ p) = ∑ p, glRho n p := Equiv.sum_comp τ (glRho n)
    have e4 : ∑ i, μ i = ∑ i, lam i + ∑ i, lam (x i) := by
      simp only [μ]; rw [sum_add_distrib]
    have e5 : ∑ i, lam (x i) = ∑ i, lam i := Equiv.sum_comp x lam
    rw [e1, e2, e3, e4, e5]
    simp only [b, ← mul_sum]
    ring
  -- `v` is antitone
  have hv : Antitone v := by
    intro p q hpq
    have h1 := hτ hpq
    have h2 : glRho n q ≤ glRho n p := by
      simp only [glRho]
      have : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpq
      linarith
    simp only [v]
    simp only [μ] at h1 ⊢
    linarith
  have hb : ∀ p q : Fin n, (q : ℕ) = p + 1 → b q + 4 ≤ b p := by
    intro p q hpq
    have hlt : p < q := by rw [Fin.lt_def]; omega
    have := hgap p q hlt
    have hpq' : (q : ℝ) = (p : ℝ) + 1 := by exact_mod_cast hpq
    simp only [b]
    rw [hpq'] at this
    linarith
  -- some initial segment is not preserved by `x`
  obtain ⟨k0, hk0, hk0x⟩ : ∃ k ≤ n, (seg n k).map x.toEmbedding ≠ seg n k := by
    by_contra hcon
    push Not at hcon
    apply hx
    ext p
    have hp1 : (p : ℕ) + 1 ≤ n := p.isLt
    have hA := hcon ((p : ℕ) + 1) hp1
    have hB := hcon (p : ℕ) (le_of_lt p.isLt)
    have h1 : x p ∈ seg n ((p : ℕ) + 1) := by
      rw [← hA, mem_map_equiv]
      simp [mem_seg]
    have h2 : ¬ ((x p : ℕ) < p) := by
      intro hlt
      have : x p ∈ (seg n (p : ℕ)).map x.toEmbedding := by
        rw [hB, mem_seg]; exact hlt
      rw [mem_map_equiv] at this
      simp [mem_seg] at this
    rw [mem_seg] at h1
    simp only [Equiv.Perm.coe_one, id_eq]
    omega
  obtain ⟨I, hI, hIle⟩ := hkey k0 hk0
  have hpos : 1 ≤ lowerPairs I + lowerPairs (I.map x.toEmbedding) := by
    by_contra hc
    push Not at hc
    have h1 : lowerPairs I = 0 := by omega
    have h2 : lowerPairs (I.map x.toEmbedding) = 0 := by omega
    have e1 := eq_seg_of_lowerPairs_eq_zero hk0 I hI h1
    have e2 := eq_seg_of_lowerPairs_eq_zero hk0 _ (by simp [hI]) h2
    rw [e1] at e2
    exact hk0x e2
  apply sum_sq_lt_of_partialSums b v hv hb _ htot k0 hk0
  · have : (1 : ℝ) ≤ ((lowerPairs I + lowerPairs (I.map x.toEmbedding) : ℕ) : ℝ) := by
      exact_mod_cast hpos
    linarith
  · intro k hk
    obtain ⟨J, -, hJ⟩ := hkey k hk
    have : (0 : ℝ) ≤ ((lowerPairs J + lowerPairs (J.map x.toEmbedding) : ℕ) : ℝ) := by
      positivity
    linarith

end Langlands.RealReductive.Dirac
