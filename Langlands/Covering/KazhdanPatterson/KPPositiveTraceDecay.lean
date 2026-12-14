import Langlands.Automorphic.Unramified.MatrixTraceGeneratingSeriesProof
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-! # Strict spectral bounds from positive sums of power traces -/

namespace Langlands.KazhdanPatterson

open Filter Finset
open scoped Classical Topology

/-- A shift minus a scalar kills one exponential while preserving decay. -/
theorem kpStrictOfPowerSum (s : Finset ℂ) (c : ℂ → ℂ)
    (h : Tendsto (fun k : ℕ => ∑ z ∈ s, c z * z ^ k) atTop (𝓝 0))
    (a : ℂ) (ha : a ∈ s) (hc : c a ≠ 0) : ‖a‖ < 1 := by
  rw [← insert_erase ha] at h
  have hn := notMem_erase a s
  generalize s.erase a = t at hn h
  clear ha
  induction t using Finset.induction_on generalizing c with
  | empty =>
    have ht := h.const_mul (c a)⁻¹
    rw [mul_zero] at ht
    apply tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp
    apply ht.congr'
    filter_upwards with k
    rw [sum_insert hn, sum_empty, add_zero, inv_mul_cancel_left₀ hc]
  | @insert b t hb ih =>
    simp only [mem_insert, not_or] at hn
    have hb' : b ∉ insert a t := by simp [Ne.symm hn.1, hb]
    rw [insert_comm] at h
    have h' := (h.comp (tendsto_add_atTop_nat 1)).sub (h.const_mul b)
    rw [mul_zero, sub_zero] at h'
    refine ih (fun z => c z * (z - b)) (mul_ne_zero hc (sub_ne_zero.mpr hn.1)) hn.2 ?_
    apply h'.congr'
    filter_upwards with k
    simp only [Function.comp_apply, sum_insert hb', pow_succ]
    rw [mul_add, add_sub_add_comm, show c b * (b ^ k * b) - b * (c b * b ^ k) = 0 by ring,
      zero_add, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun z _ => by ring

private theorem trace_power_sum {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (A : Module.End ℂ V) (s : Finset ℂ)
    (hs : A.charpoly.roots.toFinset ⊆ s) (k : ℕ) :
    LinearMap.trace ℂ V (A ^ k) = ∑ z ∈ s, (A.charpoly.roots.count z : ℂ) * z ^ k := by
  let b := Module.finBasis ℂ V
  rw [LinearMap.trace_eq_matrix_trace ℂ b, ← LinearMap.toMatrix_pow,
    Automorphic.Unramified.trace_pow_eq_sum_roots_charpoly_pow, LinearMap.charpoly_toMatrix,
    sum_multiset_map_count]
  simp only [nsmul_eq_mul]
  apply sum_subset hs
  intro z _ hz
  rw [Multiset.mem_toFinset] at hz
  simp [Multiset.count_eq_zero_of_notMem hz]

/-- The eigenvalues of each summand are strict if a positive combination of
power traces tends to zero, including in the presence of common eigenvalues. -/
theorem kpPositiveTraceDecay {ι : Type} [Fintype ι] {V : ι → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    (A : ∀ i, Module.End ℂ (V i)) (m : ι → ℝ) (hm : ∀ i, 0 < m i)
    (h : Tendsto (fun k : ℕ => ∑ i, (m i : ℂ) * LinearMap.trace ℂ (V i) (A i ^ k))
      atTop (𝓝 0)) (i : ι) (a : ℂ) (ha : Module.End.HasEigenvalue (A i) a) : ‖a‖ < 1 := by
  let s := univ.biUnion fun j => (A j).charpoly.roots.toFinset
  have hs (j : ι) : (A j).charpoly.roots.toFinset ⊆ s := 
    subset_biUnion_of_mem (fun l => (A l).charpoly.roots.toFinset) (mem_univ j)
  have har := (Polynomial.mem_roots (A i).charpoly_monic.ne_zero).mpr
    ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp ha)
  let c (z : ℂ) := ∑ j, m j * ((A j).charpoly.roots.count z : ℝ)
  have hc : 0 < c a := by
    apply sum_pos' (fun j _ => mul_nonneg (hm j).le (Nat.cast_nonneg _))
    exact ⟨i, mem_univ i, mul_pos (hm i) (Nat.cast_pos.mpr (Multiset.count_pos.mpr har))⟩
  refine kpStrictOfPowerSum s (fun z => c z) ?_ a (hs i (Multiset.mem_toFinset.mpr har))
    (Complex.ofReal_ne_zero.mpr hc.ne')
  apply h.congr'
  filter_upwards with k
  simp only [fun j => trace_power_sum (A j) s (hs j) k, mul_sum]
  rw [sum_comm]
  simp only [c, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, sum_mul, mul_assoc]

def KPPositiveTraceDecayStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] (V : ι → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    (A : ∀ i, Module.End ℂ (V i)) (m : ι → ℝ), (∀ i, 0 < m i) →
    Tendsto (fun k : ℕ => ∑ i, (m i : ℂ) * LinearMap.trace ℂ (V i) (A i ^ k)) atTop (𝓝 0) →
    ∀ i a, Module.End.HasEigenvalue (A i) a → ‖a‖ < 1

theorem kpPositiveTraceDecay_proof : KPPositiveTraceDecayStatement := by
  intro ι _ V _ _ _
  exact kpPositiveTraceDecay

end Langlands.KazhdanPatterson
