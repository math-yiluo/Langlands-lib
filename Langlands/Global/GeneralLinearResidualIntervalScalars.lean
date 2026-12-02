import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-! # Scalar factors between residual intervals of `GL_n`

In the calculation of Mœglin–Waldspurger §III.2, the inversion pairs between
two reversed intervals form a suffix in each row and a prefix in each column.
The Rankin–Selberg ratios telescope along either of these intervals of indices.
For aligned segments the difference between the counts at shifts one and zero
is a difference of two endpoint indicators. -/

set_option autoImplicit false

namespace Langlands.Global.GeneralLinearResidual

open Finset

section ScalarProduct

variable {A : Type*} [CommGroup A]

/-- The product of shifted ratios for inversion pairs between two reversed intervals.
`L t` denotes the pair factor at the first-coordinate difference shifted by `t`.
The maps `u` and `v` give the positions of the reversed coordinates in the permuted list. -/
def interIntervalFactor (L : ℤ → A) (m n : ℕ) (u v : ℕ → ℕ) : A :=
  ∏ i ∈ range m, ∏ j ∈ (range n).filter (fun j => v j < u i),
    L ((j : ℤ) - i) / L ((j : ℤ) - i + 1)

private theorem exists_filter_range_eq_Ico (p : ℕ → Prop) [DecidablePred p] {n : ℕ}
    (hp : ∀ ⦃i j⦄, i ≤ j → j < n → p i → p j) :
    ∃ a ≤ n, (range n).filter p = Ico a n := by
  by_cases h : ((range n).filter p).Nonempty
  · let a := ((range n).filter p).min' h
    have ha := min'_mem ((range n).filter p) h
    obtain ⟨han, hap⟩ := mem_filter.mp ha
    refine ⟨a, (mem_range.mp han).le, ?_⟩
    ext j
    simp only [mem_Ico, mem_filter, mem_range]
    exact ⟨fun ⟨hj, hjp⟩ => ⟨min'_le _ j (mem_filter.mpr ⟨mem_range.mpr hj, hjp⟩), hj⟩,
      fun ⟨haj, hj⟩ => ⟨hj, hp haj hj hap⟩⟩
  · exact ⟨n, le_rfl, (not_nonempty_iff_eq_empty.mp h).trans (by simp)⟩

/-- Telescoping along the suffix of each row gives the quotients in §III.2 (3).
An empty row has first index `n` and quotient `1`. -/
theorem interIntervalFactor_eq_rows (L : ℤ → A) (m n : ℕ) (u v : ℕ → ℕ)
    (hv : StrictAntiOn v (Set.Iio n)) :
    ∃ a : ℕ → ℕ,
      (∀ i, a i ≤ n ∧ (range n).filter (fun j => v j < u i) = Ico (a i) n) ∧
      interIntervalFactor L m n u v =
        ∏ i ∈ range m, L ((a i : ℤ) - i) / L ((n : ℤ) - i) := by
  have hcut (i : ℕ) := exists_filter_range_eq_Ico (fun j => v j < u i) (n := n) (by
    intro a b hab hb ha
    exact (hv.antitoneOn (lt_of_le_of_lt hab hb) hb hab).trans_lt ha)
  choose a ha hrow using hcut
  refine ⟨a, fun i => ⟨ha i, hrow i⟩, ?_⟩
  unfold interIntervalFactor
  apply prod_congr rfl
  intro i _
  rw [hrow i]
  calc
    (∏ j ∈ Ico (a i) n, L ((j : ℤ) - i) / L ((j : ℤ) - i + 1)) =
        (∏ j ∈ Ico (a i) n, (L (((j + 1 : ℕ) : ℤ) - i) / L ((j : ℤ) - i)))⁻¹ := by
      rw [← prod_inv_distrib]
      apply prod_congr rfl
      intro j _
      rw [inv_div]
      congr 2
      omega
    _ = L ((a i : ℤ) - i) / L ((n : ℤ) - i) := by
      rw [prod_Ico_div (f := fun j => L ((j : ℤ) - i)) (ha i), inv_div]

/-- Telescoping along the prefix of each column gives the quotients in §III.2 (4).
An empty column has length zero and quotient `1`. -/
theorem interIntervalFactor_eq_columns (L : ℤ → A) (m n : ℕ) (u v : ℕ → ℕ)
    (hu : StrictAntiOn u (Set.Iio m)) :
    ∃ b : ℕ → ℕ,
      (∀ j, b j ≤ m ∧ (range m).filter (fun i => v j < u i) = range (b j)) ∧
      interIntervalFactor L m n u v =
        ∏ j ∈ range n, L ((j : ℤ) - b j + 1) / L ((j : ℤ) + 1) := by
  have hcut (j : ℕ) := exists_filter_range_eq_Ico (fun i => ¬ v j < u i) (n := m) (by
    intro a b hab hb ha
    exact not_lt.mpr ((hu.antitoneOn (lt_of_le_of_lt hab hb) hb hab).trans (not_lt.mp ha)))
  choose b hb hcol using hcut
  have hcol' (j : ℕ) : (range m).filter (fun i => v j < u i) = range (b j) := by
    ext i
    have hi := Finset.ext_iff.mp (hcol j) i
    have hbm := hb j
    simp only [mem_Ico, mem_filter, mem_range, not_lt] at hi ⊢
    omega
  refine ⟨b, fun j => ⟨hb j, hcol' j⟩, ?_⟩
  calc
    interIntervalFactor L m n u v =
        ∏ j ∈ range n, ∏ i ∈ (range m).filter (fun i => v j < u i),
          L ((j : ℤ) - i) / L ((j : ℤ) - i + 1) := by
      simp only [interIntervalFactor, prod_filter]
      rw [prod_comm]
    _ = ∏ j ∈ range n, L ((j : ℤ) - b j + 1) / L ((j : ℤ) + 1) := by
      apply prod_congr rfl
      intro j _
      rw [hcol' j]
      calc
        (∏ i ∈ range (b j), L ((j : ℤ) - i) / L ((j : ℤ) - i + 1)) =
            ∏ i ∈ range (b j), L ((j : ℤ) - ((i + 1 : ℕ) : ℤ) + 1) /
              L ((j : ℤ) - i + 1) := by
          apply prod_congr rfl
          intro i _
          congr 2
          omega
        _ = L ((j : ℤ) - b j + 1) / L ((j : ℤ) + 1) := by
          rw [prod_range_div (fun i => L ((j : ℤ) - i + 1)) (b j)]
          simp

end ScalarProduct

/-- The pairs of points in `[a, b]` and `[c, d]` whose difference is `t`. -/
def intervalDifferencePairs (a b c d t : ℤ) : Finset (ℤ × ℤ) :=
  ((Icc a b).product (Icc c d)).filter fun xy => xy.1 - xy.2 = t

theorem card_intervalDifferencePairs (a b c d t : ℤ) :
    (intervalDifferencePairs a b c d t).card = (Icc a b ∩ Icc (c + t) (d + t)).card := by
  apply card_bij (fun xy _ => xy.1)
  · rintro ⟨x, y⟩ h
    obtain ⟨hxy, hdiff⟩ := mem_filter.mp h
    obtain ⟨hx, hy⟩ := mem_product.mp hxy
    have hx' := mem_Icc.mp hx
    have hy' := mem_Icc.mp hy
    simp only [mem_inter, mem_Icc]
    omega
  · rintro ⟨x, y⟩ h ⟨x', y'⟩ h' hx
    simp only [intervalDifferencePairs, mem_filter] at h h'
    exact Prod.ext hx (by omega)
  · intro x hx
    simp only [mem_inter, mem_Icc] at hx
    refine ⟨(x, x - t), ?_, rfl⟩
    exact mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_Icc.mpr hx.1, mem_Icc.mpr (by omega)⟩, by omega⟩

private theorem card_inter_insert_of_notMem {s t : Finset ℤ} {x : ℤ} (hx : x ∉ t) :
    ((s ∩ insert x t).card : ℤ) = ((s ∩ t).card : ℤ) + if x ∈ s then 1 else 0 := by
  by_cases h : x ∈ s
  · rw [inter_insert_of_mem h, card_insert_of_notMem (fun hm => hx (mem_inter.mp hm).2)]
    simp [h]
  · simp [inter_insert_of_notMem h, h]

/-- In the aligned-segment calculation of §III.2, the excess of pairs at difference one
over pairs at difference zero comes from adding `d + 1` and dropping `c`. -/
theorem card_intervalDifferencePairs_one_sub_zero (a b c d : ℤ) (hcd : c ≤ d) :
    ((intervalDifferencePairs a b c d 1).card : ℤ) - (intervalDifferencePairs a b c d 0).card =
      (if d + 1 ∈ Icc a b then 1 else 0) - (if c ∈ Icc a b then 1 else 0) := by
  have hleft : Icc c d = insert c (Icc (c + 1) d) := by
    ext x
    simp only [mem_Icc, mem_insert]
    omega
  have hright : Icc (c + 1) (d + 1) = insert (d + 1) (Icc (c + 1) d) := by
    ext x
    simp only [mem_Icc, mem_insert]
    omega
  have hc : c ∉ Icc (c + 1) d := by simp [mem_Icc]
  have hd : d + 1 ∉ Icc (c + 1) d := by simp [mem_Icc]
  rw [card_intervalDifferencePairs, card_intervalDifferencePairs, add_zero, add_zero,
    hright, hleft, card_inter_insert_of_notMem hd, card_inter_insert_of_notMem hc]
  abel

/-- A positive excess occurs exactly for linked segments, with `[c, d]` preceding `[a, b]`.
In this orientation neither segment contains the other and their union is an interval. -/
theorem card_intervalDifferencePairs_zero_lt_one_iff (a b c d : ℤ) (hcd : c ≤ d) :
    (intervalDifferencePairs a b c d 0).card < (intervalDifferencePairs a b c d 1).card ↔
      c < a ∧ a ≤ d + 1 ∧ d + 1 ≤ b := by
  have h := card_intervalDifferencePairs_one_sub_zero a b c d hcd
  simp only [mem_Icc] at h
  split_ifs at h <;> omega

end Langlands.Global.GeneralLinearResidual
