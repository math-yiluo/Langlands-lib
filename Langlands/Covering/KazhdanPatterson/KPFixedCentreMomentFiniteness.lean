import Langlands.Analysis.UniformPowerSumLowerBound
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.WeakConstantTermUniqueness
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Finiteness from positive integral weights in power trace comparisons -/

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Topology Finset HarishChandraSchwartz
open scoped Classical

variable {I : Type*} {n : ℕ}

/-- The positive moments of a family of spectral tuples give the moments of
one source tuple. Zero coordinates permit padding to a common length. -/
def HasKPIntegralPowerTraces (x : I → Fin n → ℂ) (c : I → ℕ) (u : Fin n → ℂ) (b : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → HasSum (fun i => (c i : ℂ) * ∑ j, x i j ^ k) ((b : ℂ) * ∑ j, u j ^ k)

namespace HasKPIntegralPowerTraces

variable {x : I → Fin n → ℂ} {c : I → ℕ} {u : Fin n → ℂ} {b : ℕ}

theorem scale (h : HasKPIntegralPowerTraces x c u b) (t : ℂ) :
    HasKPIntegralPowerTraces (fun i j => x i j * t) c (fun j => u j * t) b := by
  intro k hk
  simpa only [mul_pow, ← sum_mul, mul_assoc] using (h k hk).mul_right (t ^ k)

/-- The first `n` sums dominate the truncated `n`th powers of the row norms,
even though cancellation is possible inside each trace. -/
theorem summable_norm (h : HasKPIntegralPowerTraces x c u b) (hn : 0 < n) :
    Summable (fun i => (c i : ℝ) * (min ‖x i‖ 1) ^ n) := by
  obtain ⟨ε, hε, hb⟩ := Analysis.uniformPowerSumLowerBound n hn
  let P (k : ℕ) (i : I) := ‖(c i : ℂ) * ∑ j, x i j ^ k‖
  have hP : Summable (fun i => ∑ k ∈ Icc 1 n, P k i) :=
    summable_sum fun k hk => (h k (mem_Icc.mp hk).1).summable.norm
  refine Summable.of_nonneg_of_le (fun i => by positivity) ?_ (hP.div_const ε)
  intro i
  rw [le_div_iff₀ hε]
  let d := min ‖x i‖ 1
  have hd : 0 ≤ d := by unfold d; positivity
  rcases hd.eq_or_lt with he | hp
  · change (c i : ℝ) * d ^ n * ε ≤ _
    rw [← he, zero_pow hn.ne', mul_zero, zero_mul]
    exact sum_nonneg fun _ _ => norm_nonneg _
  let t := (d : ℂ)⁻¹
  have ht : ‖t‖ = d⁻¹ := by simp [t, abs_of_nonneg hd]
  have hlarge : 1 ≤ ‖t • x i‖ := by
    rw [norm_smul, ht, le_inv_mul_iff₀ hp, mul_one]
    exact min_le_left _ _
  obtain ⟨k, hk, hk'⟩ := hb _ hlarge
  refine le_trans ?_ (single_le_sum (f := fun k => P k i) (fun _ _ => norm_nonneg _) hk)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum, norm_mul, norm_pow, ht, inv_pow] at hk'
  have hk'' := (le_inv_mul_iff₀ (pow_pos hp k)).mp hk'
  change (c i : ℝ) * d ^ n * ε ≤ ‖(c i : ℂ) * ∑ j, x i j ^ k‖
  rw [norm_mul, Complex.norm_natCast, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hd (min_le_right _ _) (mem_Icc.mp hk).2) hε.le).trans hk'')
    (Nat.cast_nonneg _)

/-- Only finitely many contributing rows meet the exterior of the open unit
polydisc. After retaining those rows, the other power traces tend to zero in sum. -/
private theorem finite_approximation (h : HasKPIntegralPowerTraces x c u b) (hn : 0 < n) :
    ∃ s : Finset I, (∀ i, c i ≠ 0 → 1 ≤ ‖x i‖ → i ∈ s) ∧
      Tendsto (fun k : ℕ => (b : ℂ) * ∑ j, u j ^ k - ∑ i ∈ s, (c i : ℂ) * ∑ j, x i j ^ k)
        atTop (𝓝 0) := by
  have hs := h.summable_norm hn
  have hsmall : ∀ᶠ i in cofinite, (c i : ℝ) * (min ‖x i‖ 1) ^ n < 1 :=
    hs.tendsto_cofinite_zero.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨s, hs'⟩ := eventually_cofinite.mp hsmall |>.exists_finset_coe
  have hlt (i : I) (hi : i ∉ s) (hc : c i ≠ 0) : ‖x i‖ < 1 := by
    by_contra! hle
    have hmem : i ∉ {i | ¬ (c i : ℝ) * (min ‖x i‖ 1) ^ n < 1} := by rwa [← hs']
    apply hmem
    change ¬ (c i : ℝ) * (min ‖x i‖ 1) ^ n < 1
    rw [min_eq_right hle, one_pow, mul_one, not_lt]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hc
  refine ⟨s, fun i hc hle => Classical.byContradiction fun hi => (hlt i hi hc).not_ge hle, ?_⟩
  let J := (s : Set I)ᶜ
  let f (k : ℕ) (i : J) := (c i.val : ℂ) * ∑ j, x i.val j ^ k
  have hpt (i : J) : Tendsto (f · i) atTop (𝓝 0) := by
    by_cases hc : c i.val = 0
    · simp [f, hc]
    have ht (j : Fin n) : Tendsto (fun k : ℕ => x i.val j ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        ((norm_le_pi_norm (x i.val) j).trans_lt (hlt i.val i.property hc))
    simpa [f] using (tendsto_finsetSum univ (fun j _ => ht j)).const_mul (c i.val : ℂ)
  have hb : ∀ᶠ k in atTop, ∀ i : J,
      ‖f k i‖ ≤ (n : ℝ) * ((c i.val : ℝ) * (min ‖x i.val‖ 1) ^ n) := by
    filter_upwards [eventually_ge_atTop n] with k hk i
    by_cases hc : c i.val = 0
    · simp [f, hc]
    have hlt' := hlt i.val i.property hc
    unfold f
    rw [norm_mul, Complex.norm_natCast, min_eq_left hlt'.le, mul_left_comm (n : ℝ)]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (Nat.cast_nonneg _)
    have hpoint (j : Fin n) : ‖x i.val j ^ k‖ ≤ ‖x i.val‖ ^ n := by
      rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ _) k).trans
        (pow_le_pow_of_le_one (norm_nonneg _) hlt'.le hk)
    simpa using sum_le_sum (s := univ) (fun j _ => hpoint j)
  have ht := tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ => 0)
    ((hs.subtype J).mul_left (n : ℝ)) hpt hb
  rw [tsum_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact (s.hasSum_iff_compl.mp (h k hk)).tsum_eq

/-- In a finite exponential sum tending to zero, the coefficients on and
outside the unit circle have total zero, with repeated bases allowed. -/
private theorem large_mass_zero {J : Type*} [Fintype J] (v a : J → ℂ)
    (h : Tendsto (fun k : ℕ => ∑ j, a j * v j ^ k) atTop (𝓝 0)) :
    ∑ j, (if 1 ≤ ‖v j‖ then a j else 0) = 0 := by
  let S := univ.filter (fun j => 1 ≤ ‖v j‖)
  have hs : Tendsto (fun k : ℕ => ∑ j ∈ univ.filter (fun j => ¬ 1 ≤ ‖v j‖), a j * v j ^ k)
      atTop (𝓝 0) := by
    have ht (j) (hj : j ∈ univ.filter (fun j => ¬ 1 ≤ ‖v j‖)) :
        Tendsto (fun k : ℕ => a j * v j ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        (lt_of_not_ge (mem_filter.mp hj).2)).const_mul (a j)
    simpa using tendsto_finsetSum _ ht
  have hS : Tendsto (fun k : ℕ => ∑ j : S, v j ^ k * (Polynomial.C (a j)).eval (k : ℂ))
      atTop (𝓝 0) := by
    have h' := h.sub hs
    rw [sub_zero] at h'
    refine h'.congr fun k => ?_
    simp only [Polynomial.eval_C, mul_comm (a _)]
    rw [sum_coe_sort S (fun j => v j ^ k * a j)]
    rw [sub_eq_iff_eq_add]
    exact (sum_filter_add_sum_filter_not univ (fun j => 1 ≤ ‖v j‖) (fun j => v j ^ k * a j)).symm
  have he := sum_pow_mul_eval_eq_zero_of_tendsto (ν := fun j : S => v j)
    (fun j => (mem_filter.mp j.property).2) (Q := fun j => Polynomial.C (a j)) hS 0
  simpa only [pow_zero, one_mul, Polynomial.eval_C, sum_coe_sort, S, sum_filter] using he

private theorem large_mass (h : HasKPIntegralPowerTraces x c u b) (hn : 0 < n) :
    ∃ s : Finset I, (∀ i, c i ≠ 0 → 1 ≤ ‖x i‖ → i ∈ s) ∧
      ∑ i ∈ s, c i * (univ.filter fun j => 1 ≤ ‖x i j‖).card =
        b * (univ.filter fun j => 1 ≤ ‖u j‖).card := by
  obtain ⟨s, hs, ht⟩ := h.finite_approximation hn
  refine ⟨s, hs, ?_⟩
  let v : Fin n ⊕ (s × Fin n) → ℂ := Sum.elim u (fun p => x p.1 p.2)
  let a : Fin n ⊕ (s × Fin n) → ℂ := Sum.elim (fun _ => (b : ℂ)) (fun p => -(c p.1 : ℂ))
  have hm := large_mass_zero v a (by
    refine ht.congr fun k => ?_
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [a, v, Sum.elim_inl, Sum.elim_inr, neg_mul, sum_neg_distrib, ← mul_sum,
      sub_eq_add_neg]
    rw [← sum_coe_sort s])
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at hm
  have count (y : Fin n → ℂ) (d : ℂ) : (∑ j, if 1 ≤ ‖y j‖ then d else 0) =
      ((univ.filter fun j => 1 ≤ ‖y j‖).card : ℂ) * d := by
    rw [← sum_filter (fun j => 1 ≤ ‖y j‖) (fun _ => d), sum_const, nsmul_eq_mul]
  change (∑ j, if 1 ≤ ‖u j‖ then (b : ℂ) else 0) +
    ∑ i : s, ∑ j, (if 1 ≤ ‖x i.val j‖ then -(c i.val : ℂ) else 0) = 0 at hm
  rw [count u] at hm
  simp_rw [fun i : s => count (x i.val) (-(c i.val : ℂ))] at hm
  simp only [mul_neg, sum_neg_distrib,
    ← sub_eq_add_neg, sub_eq_zero] at hm
  apply Nat.cast_injective (R := ℂ)
  simp only [Nat.cast_sum, Nat.cast_mul, mul_comm (b : ℂ), mul_comm (c _ : ℂ)]
  rw [← sum_coe_sort s]
  exact hm.symm

/-- The sum of multiplicities of any finite set of active tuples is bounded
by the length of the source tuple times its multiplicity. -/
theorem weight_le (h : HasKPIntegralPowerTraces x c u b) (hn : 0 < n)
    (T : Finset I) (hT : ∀ i ∈ T, c i ≠ 0 ∧ x i ≠ 0) : ∑ i ∈ T, c i ≤ b * n := by
  let t := ∑ i ∈ T, ‖x i‖⁻¹
  have ht : 0 ≤ t := sum_nonneg fun _ _ => by positivity
  let y (i : I) := (t : ℂ) • x i
  have hy (i) (hi : i ∈ T) : 1 ≤ ‖y i‖ := by
    have hp := norm_pos_iff.mpr (hT i hi).2
    rw [show y i = (t : ℂ) • x i from rfl, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht]
    rw [← div_le_iff₀ hp, one_div]
    exact single_le_sum (f := fun i => ‖x i‖⁻¹) (fun _ _ => by positivity) hi
  have h' : HasKPIntegralPowerTraces y c (fun j => u j * (t : ℂ)) b := by
    have ey : y = fun i j => x i j * (t : ℂ) := by
      funext i j
      exact mul_comm _ _
    rw [ey]
    exact h.scale _
  obtain ⟨s, hs, he⟩ := h'.large_mass hn
  let N := fun i => (univ.filter fun j => 1 ≤ ‖y i j‖).card
  have hsub : T ⊆ s := fun i hi => hs i (hT i hi).1 (hy i hi)
  calc
    ∑ i ∈ T, c i ≤ ∑ i ∈ T, c i * N i := by
      refine sum_le_sum fun i hi => Nat.le_mul_of_pos_right _ (card_pos.mpr ?_)
      have hnlt := not_lt.mpr (hy i hi)
      rw [pi_norm_lt_iff zero_lt_one] at hnlt
      obtain ⟨j, hj⟩ := not_forall.mp hnlt
      exact ⟨j, mem_filter.mpr ⟨mem_univ _, le_of_not_gt hj⟩⟩
    _ ≤ ∑ i ∈ s, c i * N i := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ ≤ b * n := by
      unfold N
      rw [he]
      exact Nat.mul_le_mul_left b (by simpa using card_le_univ (univ.filter fun j => 1 ≤ ‖u j * (t : ℂ)‖))

/-- A convergent comparison of all positive power traces forces actual
finiteness of the contributing indices. No lower bound on root norms is used. -/
theorem finite (h : HasKPIntegralPowerTraces x c u b) (hn : 0 < n) :
    {i | c i ≠ 0 ∧ x i ≠ 0}.Finite := by
  by_contra hinf
  obtain ⟨T, hT, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (b * n + 1)
  have he : T.card ≤ ∑ i ∈ T, c i := by
    simpa using sum_le_sum (s := T) (f := fun _ => 1) (g := c)
      (fun i hi => Nat.one_le_iff_ne_zero.mpr (hT hi).1)
  exact Nat.not_succ_le_self _ (hcard ▸ he.trans (h.weight_le hn T (fun _ hi => hT hi)))

end HasKPIntegralPowerTraces
end Langlands.KazhdanPatterson
