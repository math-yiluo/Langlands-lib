import Langlands.Representation.Archimedean.RealLanglandsConstituentDominance
import Langlands.Representation.Archimedean.RealLanglandsDominanceCore

/-!
# Proof of strict Langlands dominance for the constituents of a real standard module

This module proves `RealLanglandsConstituentDominanceStatement`. Let `V` be irreducible, a
subquotient of a proper `(𝔤, K)`-stable subspace `W` of the `O(N)`-finite standard module of
the Langlands-ordered list `ds`, and a quotient of the standard module of the Langlands-ordered
list `es` by a nonzero intertwiner. Cut `es` into its tie classes. Inserting `M` empty classes
after the class `j` and applying the weighted inequality `weighted_le_of_eq` for every `M`
shows that the tail sums of `t^ds − t^es` after the end of each class are `≤ 0`
(`tail_sum_le`). With the equality of the totals (`sum_blockExponent_eq`) this gives the
inequality of the initial sums at the ends of the classes of `es`, and hence at every position
by concavity (`prefix_le_of_boundaries`). Strictness is `not_forall_eq_of_eq`, applied after
identifying the tie classes of `ds` with those of `es` when the exponents agree everywhere.
-/

noncomputable section

open Finset

open scoped TensorProduct

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe uV

namespace RealLanglandsDominance

open Langlands.LocalFactor.Archimedean RealInducedStandardBound RealLeviChart RealLeviSlices
  RealTieClasses RealLeviDuality

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- **Tail inequality.** For `es = flat dss` cut into tie classes and `ds` with nonincreasing
block exponents, the sum of `t^ds − t^es` over the positions after the end of the class `j` is
`≤ 0`: inserting `M` empty classes after `j` adds `M` times this tail sum to the weighted sum of
`weighted_le_of_eq`, which stays `≤ 0` for every `M`. -/
theorem tail_sum_le {n c : ℕ} {ds es : List RealBlock} {dss : Fin c → List RealBlock}
    (hN : ∑ i, sz dss i = n) (hflat : flat dss = es)
    (heq : ∀ i, ∀ x ∈ dss i, ∀ y ∈ dss i, realBlockExponent x = realBlockExponent y)
    (hlt : ∀ i j : Fin c, i < j → ∀ x ∈ dss i, ∀ y ∈ dss j,
      realBlockExponent y < realBlockExponent x)
    (hds : realRank ds = n)
    (hanti : ∀ p q : ℕ, p ≤ q → q < n →
      realPositionBlockExponent ds q ≤ realPositionBlockExponent ds p)
    {ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℝ) V}
    {π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V}
    (hirr : IsIrreducibleGKModule ρ π)
    {W : Submodule ℂ (StdSpace n ds)}
    (hW : IsGKSubmodule (realStandardRep n ds) (realStandardLie n ds) W)
    {q : W →ₗ[ℂ] V} (hq : IsGKSubquotientMap ρ π hW q)
    {p : StdSpace n es →ₗ[ℂ] V} (hp0 : p ≠ 0) (hp : IsRealStandardIntertwiner n ρ π es p)
    {j : ℕ} (hj : j < c) :
    ∑ l ∈ Ico (start (sz dss) (j + 1)) n,
      (realPositionBlockExponent ds l - realPositionBlockExponent es l) ≤ 0 := by
  set f : ℕ → ℝ := fun l => realPositionBlockExponent ds l - realPositionBlockExponent es l
    with hf
  set A := ∑ p : Fin (∑ i, sz dss i), ((cls (sz dss) p : ℕ) : ℝ) * f p with hA
  set T := ∑ l ∈ Ico (start (sz dss) (j + 1)) (∑ i, sz dss i), f l with hT
  have key : ∀ M : ℕ, A + M * T ≤ 0 := by
    intro M
    have htie := tie_pad heq hlt (j := j) M
    have h := weighted_le_of_eq ((sum_sz_pad hj dss M).trans hN)
      ((flat_pad hj dss M).trans hflat) rfl htie.1 htie.2 hds hanti hirr hW hq hp0 hp
    have e := sum_cls_pad hj dss M f
    have e' : ∑ p : Fin (∑ i, sz (pad dss j M) i), ((cls (sz (pad dss j M)) p : ℕ) : ℝ) *
        (realPositionBlockExponent ds p - realPositionBlockExponent es p) = A + M * T := e
    rw [e'] at h
    exact h
  have hT0 : T ≤ 0 := by
    by_contra hpos
    replace hpos : 0 < T := not_le.mp hpos
    obtain ⟨M, hM⟩ := exists_nat_gt (-A / T)
    have h1 := key M
    rw [div_lt_iff₀ hpos] at hM
    linarith
  rw [← hN]
  exact hT0

/-- **Initial sums at the ends of the classes.** If the sums of `t^es` and `t^ds` over all
positions agree and the tail sum of `t^ds − t^es` after the end of the class `j` is `≤ 0`
(`tail_sum_le`), then the initial sum of `t^es` up to the end of the class `j` is at most that
of `t^ds`. -/
theorem prefix_sum_le_at_start {n c : ℕ} {ds es : List RealBlock} {dss : Fin c → List RealBlock}
    (hN : ∑ i, sz dss i = n)
    (htot : ∑ l ∈ range n, realPositionBlockExponent es l =
      ∑ l ∈ range n, realPositionBlockExponent ds l)
    {j : ℕ} (hT : ∑ l ∈ Ico (start (sz dss) (j + 1)) n,
      (realPositionBlockExponent ds l - realPositionBlockExponent es l) ≤ 0) :
    ∑ l ∈ range (start (sz dss) (j + 1)), realPositionBlockExponent es l ≤
      ∑ l ∈ range (start (sz dss) (j + 1)), realPositionBlockExponent ds l := by
  have hk : start (sz dss) (j + 1) ≤ n := by rw [← hN]; exact start_le_sum (sz dss) (j + 1)
  rw [← sum_range_add_sum_Ico _ hk, ← sum_range_add_sum_Ico _ hk] at htot
  rw [sum_sub_distrib] at hT
  linarith

/-- **The ends of the classes.** If the block exponents of `flat dss` drop at the position
`0 < k < ∑ sz_i`, then `k` is the end `start (j + 1)` of a class `j`. -/
theorem exists_start_eq_of_drop {c : ℕ} {dss : Fin c → List RealBlock}
    (heq : ∀ i, ∀ x ∈ dss i, ∀ y ∈ dss i, realBlockExponent x = realBlockExponent y)
    {k : ℕ} (hk0 : 0 < k) (hk : k < ∑ i, sz dss i)
    (hdrop : realPositionBlockExponent (flat dss) k <
      realPositionBlockExponent (flat dss) (k - 1)) :
    ∃ j : Fin c, start (sz dss) ((j : ℕ) + 1) = k := by
  have h1 : k - 1 < ∑ i, sz dss i := by omega
  have hPQ : (⟨k - 1, h1⟩ : Fin (∑ i, sz dss i)) ≤ ⟨k, hk⟩ := Fin.le_def.mpr (by simp)
  have hlt : cls (sz dss) ⟨k - 1, h1⟩ < cls (sz dss) ⟨k, hk⟩ := by
    rcases (cls_mono (sz dss) hPQ).lt_or_eq with h | h
    · exact h
    · have e := const_of_tieClasses heq _ _ h
      simp only at e
      rw [e] at hdrop
      exact absurd hdrop (lt_irrefl _)
  refine ⟨cls (sz dss) ⟨k - 1, h1⟩, le_antisymm ?_ ?_⟩
  · exact (lt_cls_iff (sz dss) ⟨k, hk⟩ _).mp hlt
  · have h2 := (start_cls_le (sz dss) ⟨k - 1, h1⟩).2
    rw [← start_succ_eq] at h2
    have h3 : k - 1 < start (sz dss) ((cls (sz dss) ⟨k - 1, h1⟩ : ℕ) + 1) := h2
    omega

end RealLanglandsDominance

open RealLanglandsDominance Langlands.LocalFactor.Archimedean RealInducedStandardBound
  RealLeviChart RealLeviSlices RealTieClasses in
/-- **Strict Langlands dominance** (`RealLanglandsConstituentDominanceStatement`). -/
theorem realLanglandsConstituentDominance : RealLanglandsConstituentDominanceStatement.{uV} := by
  intro n ds es hds hes hordD hordE V _ _ ρ π _ hirr _ W hW hWtop q hq p hp0 hp
  have htot := sum_blockExponent_eq hds hes hirr hW hq hp0 hp
  have hantiD : ∀ p q : ℕ, p ≤ q → q < n →
      realPositionBlockExponent ds q ≤ realPositionBlockExponent ds p :=
    fun p q hpq hq => realPositionBlockExponent_anti ds hordD p q hpq (by rw [hds]; exact hq)
  have hantiE : ∀ p q : ℕ, p ≤ q → q < n →
      realPositionBlockExponent es q ≤ realPositionBlockExponent es p :=
    fun p q hpq hq => realPositionBlockExponent_anti es hordE p q hpq (by rw [hes]; exact hq)
  obtain ⟨c, dss, hflat, hne, heq, hlt⟩ := exists_tieClasses es hordE
  have hN : ∑ i, sz dss i = n := by rw [← realRank_flat, hflat, hes]
  -- the initial sums at every position
  have hle : ∀ k ≤ n, ∑ l ∈ range k, realPositionBlockExponent es l ≤
      ∑ l ∈ range k, realPositionBlockExponent ds l := by
    refine prefix_le_of_boundaries hantiE hantiD htot fun k hk0 hk hdrop => ?_
    rw [← hflat] at hdrop
    obtain ⟨j, rfl⟩ := exists_start_eq_of_drop heq hk0 (by rw [hN]; exact hk) hdrop
    exact prefix_sum_le_at_start hN htot
      (tail_sum_le hN hflat heq hlt hds hantiD hirr hW hq hp0 hp j.2)
  -- some position exponent differs
  have hdiff : ¬ ∀ l < n, realPositionBlockExponent es l = realPositionBlockExponent ds l := by
    intro hall
    obtain ⟨c', dssD, hflatD, hneD, heqD, hltD⟩ := exists_tieClasses ds hordD
    have hND : ∑ i, sz dssD i = n := by rw [← realRank_flat, hflatD, hds]
    have ht : ∀ l < n, realPositionBlockExponent (flat dssD) l =
        realPositionBlockExponent (flat dss) l := fun l hl => by
      rw [hflatD, hflat]
      exact (hall l hl).symm
    obtain ⟨hc, hsz⟩ := exists_eq_sz hND hN ht (sz_pos hneD) (sz_pos hne)
      (const_of_tieClasses heqD) (const_of_tieClasses heq) (strict_of_tieClasses hltD)
      (strict_of_tieClasses hlt)
    subst hc
    have hszD : sz dssD = sz dss := funext fun i => hsz i
    exact not_forall_eq_of_eq hN hflatD hszD heqD hltD hflat rfl heq hlt hirr hW hWtop hq hp0
      hp hall
  exact realLanglandsStrictlyBelow_of hds hes htot hle hdiff

end Langlands.Archimedean
