import Langlands.Algebra.WittPolynomialWeights
import Mathlib.RingTheory.Ideal.Operations

/-! # Insensitivity of Witt coordinates to the first nilpotent entry -/

open MvPolynomial
open scoped BigOperators

namespace Langlands.WittCovector

private def positionalSum (p m : ℕ) (c : ℕ → ℕ) :=
  ∑ i ∈ Finset.range (m + 1), c i * p ^ i

private theorem positionalSum_succ (p m : ℕ) (c : ℕ → ℕ) :
    positionalSum p (m + 1) c = p * positionalSum p m (fun i => c (i + 1)) + c 0 := by
  rw [positionalSum, Finset.sum_range_succ']
  simp only [pow_zero, mul_one, positionalSum, Finset.mul_sum, pow_succ' p]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ac_rfl

private def carryFirst (c : ℕ → ℕ) (a i : ℕ) := c (i + 1) + if i = 0 then a else 0

private theorem sum_carryFirst (m : ℕ) (c : ℕ → ℕ) (a : ℕ) :
    ∑ i ∈ Finset.range (m + 1), carryFirst c a i =
      (∑ i ∈ Finset.range (m + 1), c (i + 1)) + a := by
  simp [carryFirst, Finset.sum_add_distrib]

private theorem positionalSum_carryFirst (p m : ℕ) (c : ℕ → ℕ) (a : ℕ) :
    positionalSum p m (carryFirst c a) = positionalSum p m (fun i => c (i + 1)) + a := by
  simp only [positionalSum, carryFirst, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

private theorem succ_le_sum_digits_of_pow_dvd {p : ℕ} (hp : 1 < p) (m : ℕ)
    (c : ℕ → ℕ) (h0 : 0 < c 0) (hd : p ^ m ∣ positionalSum p m c) :
    m + 1 ≤ ∑ i ∈ Finset.range (m + 1), c i := by
  induction m generalizing c with
  | zero => simpa using (Nat.succ_le_of_lt h0)
  | succ m ih =>
    rw [positionalSum_succ, pow_succ'] at hd
    have hpdiv : p ∣ c 0 := (Nat.dvd_add_iff_right (dvd_mul_right p _)).mpr
      ((dvd_mul_right p _).trans hd)
    obtain ⟨a, ha⟩ := hpdiv
    have ha0 : 0 < a := Nat.pos_of_ne_zero (fun he => by simp [he] at ha; omega)
    have hd' : p ^ m ∣ positionalSum p m (carryFirst c a) := by
      apply Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < p)
      rwa [positionalSum_carryFirst, mul_add, ← ha]
    have hpos : 0 < carryFirst c a 0 := by simp [carryFirst]; omega
    have hcount := ih (carryFirst c a) hpos hd'
    rw [sum_carryFirst] at hcount
    rw [Finset.sum_range_succ', ha]
    have hmul := Nat.mul_le_mul_right a (show 2 ≤ p by omega)
    omega

section Monomials

variable {ι : Type*} (active : ι → Prop) [DecidablePred active]

private def activeSupport (s : (ι × ℕ) →₀ ℕ) :=
  s.support.filter fun i => active i.1

private def headSupport (s : (ι × ℕ) →₀ ℕ) (m : ℕ) :=
  (activeSupport active s).filter fun i => i.2 ≤ m

private theorem mem_headSupport {s : (ι × ℕ) →₀ ℕ} {m : ℕ} {i : ι × ℕ} :
    i ∈ headSupport active s m ↔ i ∈ s.support ∧ active i.1 ∧ i.2 ≤ m := by
  simp only [headSupport, activeSupport, Finset.mem_filter, and_assoc]

private theorem weight_eq_sum_active (p : ℕ) (s : (ι × ℕ) →₀ ℕ) :
    Finsupp.weight (coordinateWeight p (fun b => if active b then 1 else 0)) s =
      ∑ i ∈ activeSupport active s, s i * p ^ i.2 := by
  rw [Finsupp.weight_apply, Finsupp.sum, activeSupport, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : active i.1 <;> simp [coordinateWeight, h]

private theorem head_weight_dvd (p m : ℕ) (s : (ι × ℕ) →₀ ℕ)
    (h : p ^ m ∣ Finsupp.weight (coordinateWeight p (fun b => if active b then 1 else 0)) s) :
    p ^ m ∣ ∑ i ∈ headSupport active s m, s i * p ^ i.2 := by
  rw [weight_eq_sum_active] at h
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := activeSupport active s)
    (fun i => i.2 ≤ m) (fun i => s i * p ^ i.2)
  rw [← hsplit] at h
  apply (Nat.dvd_add_iff_left ?_).mpr h
  apply Finset.dvd_sum
  intro i hi
  have hmi : m ≤ i.2 := le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hi).2)
  exact (pow_dvd_pow p hmi).trans (dvd_mul_left _ _)

private theorem head_degree_of_weight {p : ℕ} (hp : 1 < p) (m : ℕ) (s : (ι × ℕ) →₀ ℕ)
    (h : p ^ m ∣ Finsupp.weight (coordinateWeight p (fun b => if active b then 1 else 0)) s)
    (b : ι) (hb : active b) (hs : (b, 0) ∈ s.support) :
    m + 1 ≤ ∑ i ∈ headSupport active s m, s i := by
  classical
  let t := headSupport active s m
  let c (j : ℕ) := ∑ i ∈ t with i.2 = j, s i
  have hmaps : ∀ i ∈ t, i.2 ∈ Finset.range (m + 1) :=
    fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le ((mem_headSupport active).mp hi).2.2)
  have htotal : ∑ j ∈ Finset.range (m + 1), c j = ∑ i ∈ t, s i :=
    Finset.sum_fiberwise_of_maps_to hmaps s
  have hweight : positionalSum p m c = ∑ i ∈ t, s i * p ^ i.2 := by
    rw [positionalSum, ← Finset.sum_fiberwise_of_maps_to hmaps (fun i => s i * p ^ i.2)]
    apply Finset.sum_congr rfl
    intro j _
    rw [show c j = ∑ i ∈ t with i.2 = j, s i from rfl, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
  have hc0 : 0 < c 0 := by
    have hmem : (b, 0) ∈ t.filter (fun i => i.2 = 0) :=
      Finset.mem_filter.mpr ⟨(mem_headSupport active).mpr ⟨hs, hb, Nat.zero_le _⟩, rfl⟩
    have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hs)
    exact hpos.trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem)
  rw [← htotal]
  exact succ_le_sum_digits_of_pow_dvd hp m c hc0 (hweight.symm ▸ head_weight_dvd active p m s h)

private theorem head_product_mem {R : Type*} [CommRing R] (I : Ideal R)
    (s : (ι × ℕ) →₀ ℕ) (m : ℕ) (f : ι × ℕ → R)
    (hf : ∀ i, active i.1 → i.2 ≤ m → f i ∈ I) :
    (∏ i ∈ headSupport active s m, f i ^ s i) ∈ I ^ (∑ i ∈ headSupport active s m, s i) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod (fun i hi =>
    Ideal.pow_mem_pow (hf i ((mem_headSupport active).mp hi).2.1
      ((mem_headSupport active).mp hi).2.2) (s i))

private theorem monomial_eval_eq {R : Type*} [CommRing R] {p : ℕ} (hp : 1 < p)
    (m : ℕ) (I : Ideal R) (hI : I ^ (m + 1) = ⊥) (s : (ι × ℕ) →₀ ℕ)
    (hweight : p ^ m ∣ Finsupp.weight (coordinateWeight p (fun b => if active b then 1 else 0)) s)
    (f g : ι × ℕ → R)
    (heq : ∀ i, (¬ active i.1 ∨ i.2 ≠ 0) → f i = g i)
    (hf : ∀ i, active i.1 → i.2 ≤ m → f i ∈ I)
    (hg : ∀ i, active i.1 → i.2 ≤ m → g i ∈ I) :
    s.prod (fun i n => f i ^ n) = s.prod (fun i n => g i ^ n) := by
  classical
  by_cases hd : ∃ b, active b ∧ (b, 0) ∈ s.support
  · obtain ⟨b, hb, hs⟩ := hd
    have hcount := head_degree_of_weight active hp m s hweight b hb hs
    have hzero (z : ι × ℕ → R) (hz : ∀ i, active i.1 → i.2 ≤ m → z i ∈ I) :
        s.prod (fun i n => z i ^ n) = 0 := by
      have hprod := Ideal.pow_le_pow_right hcount (head_product_mem active I s m z hz)
      rw [hI, Ideal.mem_bot] at hprod
      have hsub : headSupport active s m ⊆ s.support := fun _ hi => ((mem_headSupport active).mp hi).1
      rw [Finsupp.prod, ← Finset.prod_sdiff hsub, hprod, mul_zero]
    rw [hzero f hf, hzero g hg]
  · unfold Finsupp.prod
    apply Finset.prod_congr rfl
    intro i hi
    apply congrArg (fun r : R => r ^ s i)
    apply heq
    rcases i with ⟨b, j⟩
    by_cases h : j = 0
    · subst j
      exact Or.inl (fun hb => hd ⟨b, hb, hi⟩)
    · exact Or.inr h

/-- Evaluation is invariant under changing only the first active entry,
when both active initial blocks take values in the ideal. -/
def HasNilpotentHeadInvariance {R : Type*} [CommRing R]
    (I : Ideal R) (m : ℕ) (P : MvPolynomial (ι × ℕ) ℤ) : Prop :=
  ∀ (f g : ι × ℕ → R), (∀ i, (¬ active i.1 ∨ i.2 ≠ 0) → f i = g i) →
    (∀ i, active i.1 → i.2 ≤ m → f i ∈ I) →
    (∀ i, active i.1 → i.2 ≤ m → g i ∈ I) →
    aeval f P = aeval g P

/-- In a Witt coordinate sufficiently far from the beginning of a
nilpotent block, changing the first active entry within the nilpotent ideal
preserves the value of the coordinate. -/
theorem aeval_eq_of_nilpotent_head {R : Type*} [CommRing R] {p m n : ℕ} (hp : 1 < p) (hmn : m ≤ n)
    (I : Ideal R) (hI : I ^ (m + 1) = ⊥)
    (P : MvPolynomial (ι × ℕ) ℤ)
    (hP : IsWeightedHomogeneous (coordinateWeight p (fun b => if active b then 1 else 0)) P (p ^ n)) :
    HasNilpotentHeadInvariance active I m P := by
  intro f g heq hf hg
  have hsum : ∀ e : ι × ℕ → R,
      aeval e P = ∑ s ∈ P.support, algebraMap ℤ R (P.coeff s) * s.prod (fun i t => e i ^ t) := by
    intro e
    conv_lhs => rw [P.as_sum]
    simp only [map_sum, aeval_monomial]
  rw [hsum f, hsum g]
  apply Finset.sum_congr rfl
  intro s hs
  have hw := hP (mem_support_iff.mp hs)
  have hdvd : p ^ m ∣ Finsupp.weight (coordinateWeight p (fun b => if active b then 1 else 0)) s :=
    hw ▸ pow_dvd_pow p hmn
  rw [monomial_eval_eq active hp m I hI s hdvd f g heq hf hg]

end Monomials

end Langlands.WittCovector
