import Mathlib.Algebra.BigOperators.Module
import Langlands.Representation.Archimedean.RealLanglandsConstituentDominanceProof

/-!
# A sum of squares for comparing Langlands exponents

Equal totals and inequalities of initial sums compare the sums of squared exponents.
The comparison survives a common shift of the exponents and is strict if an initial
sum inequality is strict.
-/

open Finset
open scoped TensorProduct

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem compare_shifted_squares_range {n : ℕ} (a b : ℕ → ℝ) (v : ℝ)
    (hanti : ∀ i, i + 1 < n → a (i + 1) ≤ a i)
    (htotal : ∑ i ∈ range n, a i = ∑ i ∈ range n, b i)
    (hprefix : ∀ k ≤ n, ∑ i ∈ range k, a i ≤ ∑ i ∈ range k, b i) :
    (∑ i ∈ range n, (a i + v) ^ 2) ≤ ∑ i ∈ range n, (b i + v) ^ 2 ∧
      ((∃ i < n, a i ≠ b i) →
        (∑ i ∈ range n, (a i + v) ^ 2) < ∑ i ∈ range n, (b i + v) ^ 2) := by
  let d : ℕ → ℝ := fun i => b i - a i
  have hsum : ∑ i ∈ range n, d i = 0 := by
    change (∑ i ∈ range n, (b i - a i)) = 0
    rw [sum_sub_distrib, htotal, sub_self]
  have hpartial (k : ℕ) (hk : k ≤ n) : 0 ≤ ∑ i ∈ range k, d i := by
    change 0 ≤ ∑ i ∈ range k, (b i - a i)
    rw [sum_sub_distrib]
    exact sub_nonneg.mpr (hprefix k hk)
  have hterm : ∑ i ∈ range (n - 1), (a (i + 1) - a i) * (∑ j ∈ range (i + 1), d j) ≤ 0 := by
    apply sum_nonpos
    intro i hi
    have hi' := mem_range.mp hi
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hanti i (by omega)))
      (hpartial _ (by omega))
  have hcross : 0 ≤ ∑ i ∈ range n, a i * d i := by
    have h := sum_range_by_parts a d n
    simp only [smul_eq_mul, hsum, mul_zero, zero_sub] at h
    linarith
  have hdifference :
      (∑ i ∈ range n, (b i + v) ^ 2) - (∑ i ∈ range n, (a i + v) ^ 2) =
        (∑ i ∈ range n, d i ^ 2) + 2 * ∑ i ∈ range n, a i * d i := by
    calc
      _ = ∑ i ∈ range n, (d i ^ 2 + 2 * (a i * d i) + (2 * v) * d i) := by
        rw [← sum_sub_distrib]
        apply sum_congr rfl
        intro i _
        dsimp [d]
        ring
      _ = _ := by
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hsum, mul_zero, add_zero]
  have hsq : 0 ≤ ∑ i ∈ range n, d i ^ 2 := sum_nonneg fun i _ => sq_nonneg (d i)
  refine ⟨by linarith, ?_⟩
  rintro ⟨i, hi, hdiff⟩
  have hpos : 0 < ∑ j ∈ range n, d j ^ 2 :=
    sum_pos' (fun j _ => sq_nonneg (d j)) ⟨i, mem_range.mpr hi,
      sq_pos_of_ne_zero (sub_ne_zero.mpr hdiff.symm)⟩
  linarith

private theorem sum_shifted_squares_eq_range (xs : List ℝ) (v : ℝ) :
    (xs.map (fun x => (x + v) ^ 2)).sum =
      ∑ i ∈ range xs.length, (xs.getD i 0 + v) ^ 2 := by
  let f : ℝ → ℝ := fun x => (x + v) ^ 2
  change (xs.map f).sum = ∑ i ∈ range xs.length, f (xs.getD i 0)
  calc
    (xs.map f).sum = ((xs.map f).take (xs.map f).length).sum := by rw [List.take_length]
    _ = _ := ?_
  rw [RealLanglandsDominance.sum_take_eq_sum_range, List.length_map]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have himap : i < (xs.map f).length := by simpa using hi'
  rw [List.getD_eq_getElem _ _ himap, List.getElem_map, List.getD_eq_getElem _ _ hi']

/-- Majorization compares the sum of squared entries even after adding a common real
shift. A strict initial-sum inequality gives a strict comparison. -/
theorem sum_shifted_squares_of_prefix_le {xs ys : List ℝ}
    (hlen : xs.length = ys.length) (hanti : xs.Pairwise (· ≥ ·))
    (htotal : xs.sum = ys.sum)
    (hprefix : ∀ k, (xs.take k).sum ≤ (ys.take k).sum) (v : ℝ) :
    (xs.map (fun x => (x + v) ^ 2)).sum ≤ (ys.map (fun y => (y + v) ^ 2)).sum ∧
      ((∃ k, (xs.take k).sum < (ys.take k).sum) →
        (xs.map (fun x => (x + v) ^ 2)).sum < (ys.map (fun y => (y + v) ^ 2)).sum) := by
  rw [sum_shifted_squares_eq_range, sum_shifted_squares_eq_range, ← hlen]
  have htotal' : ∑ i ∈ range xs.length, xs.getD i 0 = ∑ i ∈ range xs.length, ys.getD i 0 := by
    rw [← RealLanglandsDominance.sum_take_eq_sum_range, ← RealLanglandsDominance.sum_take_eq_sum_range,
      List.take_length, hlen, List.take_length]
    exact htotal
  have hprefix' (k : ℕ) : ∑ i ∈ range k, xs.getD i 0 ≤ ∑ i ∈ range k, ys.getD i 0 := by
    simpa only [RealLanglandsDominance.sum_take_eq_sum_range] using hprefix k
  have hanti' (i : ℕ) (hi : i + 1 < xs.length) : xs.getD (i + 1) 0 ≤ xs.getD i 0 := by
    have hi' : i < xs.length := by omega
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi']
    exact List.pairwise_iff_getElem.mp hanti i (i + 1) hi' hi (by omega)
  obtain ⟨hle, hlt⟩ := compare_shifted_squares_range (fun i => xs.getD i 0)
    (fun i => ys.getD i 0) v hanti' htotal' (fun k _ => hprefix' k)
  refine ⟨hle, fun ⟨k, hk⟩ => hlt ?_⟩
  by_contra! hentry
  have hk' : k < xs.length := by
    by_contra! h
    rw [List.take_of_length_le h, List.take_of_length_le (hlen ▸ h), htotal] at hk
    exact (lt_irrefl _) hk
  have heq : ∑ i ∈ range k, xs.getD i 0 = ∑ i ∈ range k, ys.getD i 0 :=
    sum_congr rfl fun i hi => hentry i ((mem_range.mp hi).trans hk')
  rw [RealLanglandsDominance.sum_take_eq_sum_range, RealLanglandsDominance.sum_take_eq_sum_range,
    heq] at hk
  exact (lt_irrefl _) hk

open Langlands.LocalFactor.Archimedean RealLanglandsDominance RealInducedStandardBound
  RealLeviChart RealLeviSlices RealTieClasses RealLeviDuality in
/-- The shifted sum of squared position exponents decreases weakly on a real Langlands
constituent. It decreases strictly if the constituent is a quotient of a proper stable
submodule of the original standard module. -/
theorem realLanglandsConstituentShiftedSquares {n : ℕ} {ds es : List RealBlock}
    (hds : realRank ds = n) (hes : realRank es = n)
    (hordD : IsRealLanglandsOrdered ds) (hordE : IsRealLanglandsOrdered es)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℝ) V}
    {π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V}
    (hGK : IsRealGKModule n ρ π) (hirr : IsIrreducibleGKModule ρ π)
    (hadm : IsAdmissibleGKModule ρ)
    {W : Submodule ℂ (StdSpace n ds)}
    (hW : IsGKSubmodule (realStandardRep n ds) (realStandardLie n ds) W)
    {q : W →ₗ[ℂ] V} (hq : IsGKSubquotientMap ρ π hW q)
    {p : StdSpace n es →ₗ[ℂ] V} (hp0 : p ≠ 0) (hp : IsRealStandardIntertwiner n ρ π es p)
    (v : ℝ) :
    ((realLanglandsExponentList es).map (fun x => (x + v) ^ 2)).sum ≤
      ((realLanglandsExponentList ds).map (fun x => (x + v) ^ 2)).sum ∧
    (W ≠ ⊤ → ((realLanglandsExponentList es).map (fun x => (x + v) ^ 2)).sum <
      ((realLanglandsExponentList ds).map (fun x => (x + v) ^ 2)).sum) := by
  have htot := sum_blockExponent_eq hds hes hirr hW hq hp0 hp
  have hantiD (i j : ℕ) (hij : i ≤ j) (hj : j < n) :
      realPositionBlockExponent ds j ≤ realPositionBlockExponent ds i :=
    realPositionBlockExponent_anti ds hordD i j hij (hds ▸ hj)
  have hantiE (i j : ℕ) (hij : i ≤ j) (hj : j < n) :
      realPositionBlockExponent es j ≤ realPositionBlockExponent es i :=
    realPositionBlockExponent_anti es hordE i j hij (hes ▸ hj)
  obtain ⟨c, dss, hflat, _, heq, hlt⟩ := exists_tieClasses es hordE
  have hN : ∑ i, sz dss i = n := by rw [← realRank_flat, hflat, hes]
  have hle : ∀ k ≤ n, ∑ l ∈ range k, realPositionBlockExponent es l ≤
      ∑ l ∈ range k, realPositionBlockExponent ds l := by
    refine prefix_le_of_boundaries hantiE hantiD htot fun k hk0 hk hdrop => ?_
    rw [← hflat] at hdrop
    obtain ⟨j, rfl⟩ := exists_start_eq_of_drop heq hk0 (hN ▸ hk) hdrop
    exact prefix_sum_le_at_start hN htot
      (tail_sum_le hN hflat heq hlt hds hantiD hirr hW hq hp0 hp j.2)
  have hlenD : (realLanglandsExponentList ds).length = n :=
    (realLanglandsExponentList_length ds).trans hds
  have hlenE : (realLanglandsExponentList es).length = n :=
    (realLanglandsExponentList_length es).trans hes
  have htotal : (realLanglandsExponentList es).sum = (realLanglandsExponentList ds).sum := by
    rw [← sum_take_realLanglandsExponentList, ← sum_take_realLanglandsExponentList,
      List.take_of_length_le hlenE.le, List.take_of_length_le hlenD.le] at htot
    exact htot
  have hprefix (k : ℕ) :
      ((realLanglandsExponentList es).take k).sum ≤ ((realLanglandsExponentList ds).take k).sum := by
    rcases le_or_gt k n with hk | hk
    · simpa only [sum_take_realLanglandsExponentList] using hle k hk
    · rw [List.take_of_length_le (hlenE.le.trans hk.le),
        List.take_of_length_le (hlenD.le.trans hk.le), htotal]
  have hanti : (realLanglandsExponentList es).Pairwise (· ≥ ·) := by
    refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
    rw [← List.getD_eq_getElem _ 0 hi, ← List.getD_eq_getElem _ 0 hj,
      getD_realLanglandsExponentList, getD_realLanglandsExponentList]
    exact hantiE i j hij.le (hlenE ▸ hj)
  obtain ⟨hweak, hstrict⟩ :=
    sum_shifted_squares_of_prefix_le (hlenE.trans hlenD.symm) hanti htotal hprefix v
  exact ⟨hweak, fun hWtop => hstrict
    (realLanglandsConstituentDominance n ds es hds hes hordD hordE V ρ π hGK hirr hadm
      W hW hWtop q hq p hp0 hp).2.2⟩

end Langlands.Archimedean
