import Langlands.Stabilization.Local.Archimedean.GammaOneSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.PSeries

/-! # Proof of the series for `Γ₁` in MW IX.5.4

Mœglin–Waldspurger, vol. 2, printed p. 1070, between (4) and (5). We first prove a `HasSum`
identity for digamma differences by taking the logarithmic derivative of a normalized gamma
quotient. It gives `HasSum` for consecutive pairs of terms of the `Γ₁` series. The individual
terms enter the result through their partial sums in the original order, starting at `k = 1`.
-/

noncomputable section

open Complex Filter Topology

namespace Langlands.Stabilization.Local.Archimedean

/-- The correction to `1` in the factor of index `n` of the normalized quotient. -/
private def ratioTerm (z w : ℂ) (n : ℕ) (t : ℂ) : ℂ :=
  t * (z - w) / ((z + t + n) * (w + n))

private theorem ratio_bound (z w : ℂ) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℂ, ‖t‖ < 1 →
      ‖ratioTerm z w n t‖ ≤ 4 * ‖z - w‖ * (1 / (n : ℝ) ^ 2) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop
    (2 * (‖z‖ + 1 + ‖w‖)))] with n hn t ht
  have hn' : 0 < (n : ℝ) := lt_trans (by positivity) hn
  have hz : (n : ℝ) / 2 ≤ ‖z + t + n‖ := by
    have h := norm_sub_norm_le (n : ℂ) (-(z + t))
    rw [norm_natCast, norm_neg, sub_neg_eq_add, add_comm (n : ℂ)] at h
    linarith [norm_add_le z t, norm_nonneg w]
  have hw : (n : ℝ) / 2 ≤ ‖w + n‖ := by
    have h := norm_sub_norm_le (n : ℂ) (-w)
    rw [norm_natCast, norm_neg, sub_neg_eq_add, add_comm (n : ℂ)] at h
    linarith [norm_nonneg z]
  rw [ratioTerm, norm_div, norm_mul, norm_mul]
  calc
    _ ≤ 1 * ‖z - w‖ / (((n : ℝ) / 2) * (n / 2)) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right ht.le (norm_nonneg _)) (by positivity)
        (mul_le_mul hz hw (by positivity) (norm_nonneg _))
    _ = _ := by ring

private theorem add_nat_ne {z : ℂ} (hz : ∀ m : ℕ, z ≠ -m) (n : ℕ) : z + n ≠ 0 :=
  fun h => hz n (eq_neg_of_add_eq_zero_left h)

/-- Four Euler approximants with the same cutoff cancel the factorials and powers of `n`. -/
private theorem finite_ratio {z w t : ℂ} (hz : ∀ m : ℕ, z ≠ -m) (hw : ∀ m : ℕ, w ≠ -m)
    (hzt : ∀ m : ℕ, z + t ≠ -m) (hwt : ∀ m : ℕ, w + t ≠ -m) {n : ℕ} (hn : n ≠ 0) :
    (∏ j ∈ Finset.range (n + 1), (1 + ratioTerm z w j t)) =
      GammaSeq (z + t) n / GammaSeq (w + t) n * (GammaSeq w n / GammaSeq z n) := by
  have hf (j : ℕ) : 1 + ratioTerm z w j t =
      (z + j) * (w + t + j) / ((z + t + j) * (w + j)) := by
    have h1 := add_nat_ne hzt j
    have h2 := add_nat_ne hw j
    unfold ratioTerm
    field_simp
    ring
  have hc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hp (a : ℂ) : (n : ℂ) ^ a ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hc)
  have he (a : ℂ) (ha : ∀ m : ℕ, a ≠ -m) : ∏ j ∈ Finset.range (n + 1), (a + j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => add_nat_ne ha j
  have hn' : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  simp only [hf, Finset.prod_div_distrib, Finset.prod_mul_distrib, GammaSeq,
    cpow_add _ _ hc]
  field_simp [he _ hz, he _ hw, he _ hzt, he _ hwt, hp]

private theorem ratio_logDeriv {z w : ℂ} (hz : ∀ m : ℕ, z ≠ -m) (hw : ∀ m : ℕ, w ≠ -m)
    (n : ℕ) : logDeriv (fun t => 1 + ratioTerm z w n t) 0 = (w + n)⁻¹ - (z + n)⁻¹ := by
  have h1 := add_nat_ne hz n
  have h2 := add_nat_ne hw n
  have h : HasDerivAt (fun t => 1 + ratioTerm z w n t) _ 0 :=
    ((((hasDerivAt_id' (0 : ℂ)).mul_const (z - w)).div
      ((((hasDerivAt_id' (0 : ℂ)).const_add z).add_const (n : ℂ)).mul_const (w + n))
      (by simpa using mul_ne_zero h1 h2))).const_add 1
  rw [logDeriv_apply, h.deriv]
  simp only [ratioTerm, zero_mul, zero_div, add_zero, sub_zero, div_one, one_mul]
  field_simp
  ring

private theorem gamma_logDeriv {z : ℂ} (hz : ∀ m : ℕ, z ≠ -m) :
    logDeriv (fun t => Gamma (z + t)) 0 = digamma z := by
  have h : HasDerivAt (fun t => Gamma (z + t)) (deriv Gamma z * 1) 0 :=
    (differentiableAt_Gamma _ hz).hasDerivAt.comp_of_eq 0
      ((hasDerivAt_id' (0 : ℂ)).const_add z) (by simp)
  rw [logDeriv_apply, h.deriv, mul_one, add_zero, digamma_def, logDeriv_apply]

private theorem ratio_limit {z w t : ℂ} (hz : ∀ m : ℕ, z ≠ -m) (hw : ∀ m : ℕ, w ≠ -m)
    (hzt : ∀ m : ℕ, z + t ≠ -m) (hwt : ∀ m : ℕ, w + t ≠ -m) {v : ℂ}
    (hv : HasProd (fun n => 1 + ratioTerm z w n t) v) :
    v = Gamma (z + t) / Gamma (w + t) * (Gamma w / Gamma z) := by
  have h := ((GammaSeq_tendsto_Gamma (z + t)).div (GammaSeq_tendsto_Gamma (w + t))
    (Gamma_ne_zero hwt)).mul ((GammaSeq_tendsto_Gamma w).div (GammaSeq_tendsto_Gamma z)
      (Gamma_ne_zero hz))
  apply tendsto_nhds_unique_of_eventuallyEq
    (hv.tendsto_prod_nat.comp (tendsto_add_atTop_nat 1)) h
  filter_upwards [eventually_gt_atTop 0] with n hn using finite_ratio hz hw hzt hwt hn.ne'

private theorem gamma_ratio_logDeriv {z w : ℂ} (hz : ∀ m : ℕ, z ≠ -m) (hw : ∀ m : ℕ, w ≠ -m) :
    logDeriv (fun t => Gamma (z + t) / Gamma (w + t) * (Gamma w / Gamma z)) 0 =
      digamma z - digamma w := by
  have hd {a : ℂ} (ha : ∀ m : ℕ, a ≠ -m) : DifferentiableAt ℂ (fun t => Gamma (a + t)) 0 := by
    exact DifferentiableAt.comp (𝕜 := ℂ) (f := fun t => a + t) (g := Gamma) 0
      (by simpa using differentiableAt_Gamma _ ha) (by fun_prop)
  rw [logDeriv_mul_const _ _ (div_ne_zero (Gamma_ne_zero hw) (Gamma_ne_zero hz)),
    logDeriv_fun_div 0 (by simpa using Gamma_ne_zero hz) (by simpa using Gamma_ne_zero hw)
      (hd hz) (hd hw), gamma_logDeriv hz, gamma_logDeriv hw]

/-- The logarithmic derivative of the ratio of two gamma functions, expanded by Euler's limit. -/
theorem digamma_difference_hasSum {z w : ℂ} (hz : ∀ m : ℕ, z ≠ -m) (hw : ∀ m : ℕ, w ≠ -m) :
    HasSum (fun n : ℕ => (w + n)⁻¹ - (z + n)⁻¹) (digamma z - digamma w) := by
  -- The reciprocal gamma function is entire and its zeros are exactly the poles of gamma.
  let U (a : ℂ) := {t : ℂ | (Gamma (a + t))⁻¹ ≠ 0}
  have hU (a : ℂ) : IsOpen (U a) :=
    isOpen_ne_fun (differentiable_one_div_Gamma.continuous.comp (continuous_const.add
      continuous_id)) continuous_const
  have hne {a t : ℂ} (h : t ∈ U a) : ∀ m : ℕ, a + t ≠ -m :=
    fun m hm => h (by rw [(Gamma_eq_zero_iff _).mpr ⟨m, hm⟩, inv_zero])
  let D := {t : ℂ | ‖t‖ < 1} ∩ (U z ∩ U w)
  have ho : IsOpen D := (isOpen_lt continuous_norm continuous_const).inter ((hU z).inter (hU w))
  have h0 : (0 : ℂ) ∈ D := by simp [D, U, Gamma_ne_zero hz, Gamma_ne_zero hw]
  have hd (n : ℕ) : DifferentiableOn ℂ (ratioTerm z w n) D := by
    intro t ht
    have h := mul_ne_zero (add_nat_ne (hne ht.2.1) n) (add_nat_ne hw n)
    exact ((differentiableWithinAt_id.mul_const (z - w)).div
      (((differentiableWithinAt_id.const_add z).add_const (n : ℂ)).mul_const (w + n)) h)
  let F (n : ℕ) (t : ℂ) := 1 + ratioTerm z w n t
  let g (t : ℂ) := ∏' n, F n t
  have hprod : HasProdLocallyUniformlyOn F g D := by
    refine Summable.hasProdLocallyUniformlyOn_nat_one_add (f := ratioTerm z w) ho
      ((Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)).mul_left (4 * ‖z - w‖)) ?_
      (fun n => (hd n).continuousOn)
    filter_upwards [ratio_bound z w] with n hn t ht using hn t ht.1
  -- The initial products identify the limit of the net over all finite subsets.
  have he : g =ᶠ[𝓝 0] fun t => Gamma (z + t) / Gamma (w + t) * (Gamma w / Gamma z) := by
    filter_upwards [ho.mem_nhds h0] with t ht
    exact ratio_limit hz hw (hne ht.2.1) (hne ht.2.2) (hprod.hasProd ht)
  have hg : g 0 ≠ 0 := by simp [g, F, ratioTerm]
  have hdf (n : ℕ) : DifferentiableOn ℂ (F n) D :=
    fun t ht => (hd n t ht).const_add (1 : ℂ)
  -- Apply the limit theorem to that same net, so its logarithmic derivatives give `HasSum`.
  have ht := logDeriv_tendsto ho h0 hprod (.of_forall (by fun_prop)) hg
  rw [(logDeriv_congr_nhds he).eq_of_nhds, gamma_ratio_logDeriv hz hw] at ht
  apply ht.congr
  intro b
  rw [logDeriv_fun_prod (f := F) (fun n _ => by simp [F, ratioTerm])
    (fun n _ => (hdf n 0 h0).differentiableAt (ho.mem_nhds h0))]
  exact Finset.sum_congr rfl fun n _ => ratio_logDeriv hz hw n

/-! ## Pairing adjacent terms of the ordered series -/

private theorem term_fraction {s : ℂ} (hs : ∀ k : ℤ, k ≠ 0 → s ≠ k) (k : ℕ) (hk : k ≠ 0) :
    gammaOneTerm s k = -(-1 : ℂ)^k * (((k : ℂ) + s)⁻¹ + ((k : ℂ) - s)⁻¹) / 2 := by
  have h1 : (k : ℂ) + s ≠ 0 := fun h => hs (-k) (by omega) (by
    push_cast
    linear_combination h)
  have h2 : (k : ℂ) - s ≠ 0 := fun h => hs k (by omega) (by
    push_cast
    linear_combination -h)
  rw [gammaOneTerm, show s ^ 2 - (k : ℂ) ^ 2 = -((k + s) * (k - s)) by ring]
  field_simp
  ring

private theorem term_odd {s : ℂ} (hs : ∀ k : ℤ, k ≠ 0 → s ≠ k) (n : ℕ) :
    gammaOneTerm s (2 * n + 1) =
      (((1 + s) / 2 + n)⁻¹ + ((1 - s) / 2 + n)⁻¹) / 4 := by
  rw [term_fraction hs _ (by omega), pow_succ, pow_mul]
  push_cast
  rw [show (1 + s) / 2 + n = (2 * (n : ℂ) + 1 + s) / 2 by ring,
    show (1 - s) / 2 + n = (2 * (n : ℂ) + 1 - s) / 2 by ring]
  rw [inv_div, inv_div, neg_one_sq, one_pow]
  ring

private theorem term_even {s : ℂ} (hs : ∀ k : ℤ, k ≠ 0 → s ≠ k) (n : ℕ) :
    gammaOneTerm s (2 * n + 1 + 1) =
      -((s / 2 + 1 + n)⁻¹ + (-s / 2 + 1 + n)⁻¹) / 4 := by
  rw [term_fraction hs _ (by omega), pow_succ, pow_succ, pow_mul]
  push_cast
  rw [show s / 2 + 1 + n = (2 * (n : ℂ) + 1 + 1 + s) / 2 by ring,
    show -s / 2 + 1 + n = (2 * (n : ℂ) + 1 + 1 - s) / 2 by ring]
  rw [inv_div, inv_div, neg_one_sq, one_pow]
  ring

private theorem pairs_sum {s : ℂ} (hs : ∀ k : ℤ, k ≠ 0 → s ≠ k) :
    HasSum (fun n : ℕ => gammaOneTerm s (2 * n + 1) + gammaOneTerm s (2 * n + 1 + 1))
      (gammaOneReg s) := by
  have h1 : ∀ n : ℕ, s / 2 + 1 ≠ -n := by
    intro n h
    apply hs (-2 * n - 2) (by omega)
    push_cast
    linear_combination 2 * h
  have h2 : ∀ n : ℕ, (1 + s) / 2 ≠ -n := by
    intro n h
    apply hs (-2 * n - 1) (by omega)
    push_cast
    linear_combination 2 * h
  have h3 : ∀ n : ℕ, -s / 2 + 1 ≠ -n := by
    intro n h
    apply hs (2 * n + 2) (by omega)
    push_cast
    linear_combination -2 * h
  have h4 : ∀ n : ℕ, (1 - s) / 2 ≠ -n := by
    intro n h
    apply hs (2 * n + 1) (by omega)
    push_cast
    linear_combination -2 * h
  have h := ((digamma_difference_hasSum h1 h2).add (digamma_difference_hasSum h3 h4)).div_const 4
  rw [gammaOneReg, show digamma (s / 2 + 1) + digamma (-s / 2 + 1) - digamma ((1 + s) / 2) -
    digamma ((1 - s) / 2) = digamma (s / 2 + 1) - digamma ((1 + s) / 2) +
      (digamma (-s / 2 + 1) - digamma ((1 - s) / 2)) by ring]
  refine h.congr_fun fun n => ?_
  rw [term_odd hs, term_even hs]
  ring

private theorem odd_tendsto_zero {s : ℂ} (hs : ∀ k : ℤ, k ≠ 0 → s ≠ k) :
    Tendsto (fun n : ℕ => gammaOneTerm s (2 * n + 1)) atTop (𝓝 0) := by
  have ht (a : ℂ) : Tendsto (fun n : ℕ => (a + n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv₀_cobounded.comp ((tendsto_const_add_cobounded a).comp
      tendsto_natCast_atTop_cobounded)
  simpa only [term_odd hs, add_zero, zero_div] using
    ((ht ((1 + s) / 2)).add (ht ((1 - s) / 2))).div_const 4

private theorem sum_even (s : ℂ) (n : ℕ) :
    (∑ j ∈ Finset.range (2 * n), gammaOneTerm s (j + 1)) =
    ∑ j ∈ Finset.range n, (gammaOneTerm s (2 * j + 1) + gammaOneTerm s (2 * j + 1 + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, add_assoc]

/-- The digamma difference formula and convergence of every initial sum sequence for `Γ₁`,
including at the removable singularity `s = 0`. -/
theorem gammaOneSeries : GammaOneSeriesStatement := by
  refine ⟨fun _ _ hz hw => digamma_difference_hasSum hz hw, ?_⟩
  intro s hs
  let S (n : ℕ) := ∑ j ∈ Finset.range n, gammaOneTerm s (j + 1)
  have he : Tendsto (fun n => S (2 * n)) atTop (𝓝 (gammaOneReg s)) := by
    simpa only [S, sum_even] using (pairs_sum hs).tendsto_sum_nat
  have ho : Tendsto (fun n => S (2 * n + 1)) atTop (𝓝 (gammaOneReg s)) := by
    simpa only [S, Finset.sum_range_succ, add_zero] using he.add (odd_tendsto_zero hs)
  -- Evaluate both subsequences at `n / 2`. One of their values is exactly `S n`.
  change Tendsto S atTop _
  refine tendsto_iff_forall_eventually_mem.mpr fun u hu => ?_
  have hd := Nat.tendsto_div_const_atTop (n := 2) (by decide)
  filter_upwards [(he.comp hd).eventually hu, (ho.comp hd).eventually hu] with n hn hn'
  change S (2 * (n / 2)) ∈ u at hn
  change S (2 * (n / 2) + 1) ∈ u at hn'
  rcases show 2 * (n / 2) = n ∨ 2 * (n / 2) + 1 = n by omega with h | h
  · rwa [h] at hn
  · rwa [h] at hn'

end Langlands.Stabilization.Local.Archimedean
