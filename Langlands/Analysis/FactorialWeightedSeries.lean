import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Power series with coefficients of size `1 / √n!`

A power series `∑ zⁿ bₙ` in a Banach space whose coefficients satisfy `‖bₙ‖ ≤ M / √n!` is
entire, since `Rⁿ / √n! ≤ √(exp R²)`. Two instances matter here. The map
`z ↦ (zᵏ / √k!)ₖ` from `ℂ` to `ℓ¹` is holomorphic, and for every `p ∈ ℓ¹` the function
`t ↦ ∑ₖ tᵏ pₖ / √k!` is entire, so real smooth on `ℝ`. Pairing the two gives the exponential:
`∑ₖ tᵏ (zᵏ / √k!) / √k! = exp (t z)`.
-/

noncomputable section

set_option autoImplicit false

open scoped Nat NNReal ENNReal Topology

namespace Langlands.Analysis.HolomorphicFamily

/-- `xⁿ / √n! ≤ √(exp x²)` for `x ≥ 0`, from `(x²)ⁿ / n! ≤ exp x²`. -/
theorem pow_div_sqrt_factorial_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n / Real.sqrt (n ! : ℝ) ≤ Real.sqrt (Real.exp (x ^ 2)) := by
  have h : x ^ n / Real.sqrt (n ! : ℝ) = Real.sqrt ((x ^ 2) ^ n / n !) := by
    rw [Real.sqrt_div' _ (Nat.cast_nonneg _), ← pow_mul, mul_comm, pow_mul,
      Real.sqrt_sq (pow_nonneg hx n)]
  rw [h]
  exact Real.sqrt_le_sqrt (Real.pow_div_factorial_le_exp _ (sq_nonneg x) n)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The power series `∑ zⁿ bₙ` with `‖bₙ‖ ≤ M / √n!` has infinite radius of convergence. -/
theorem radius_mkPiRing_eq_top_of_norm_le {b : ℕ → F} {M : ℝ}
    (hb : ∀ n, ‖b n‖ ≤ M / Real.sqrt (n ! : ℝ)) :
    FormalMultilinearSeries.radius
      (fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (b n) :
        FormalMultilinearSeries ℂ ℂ F) = ⊤ := by
  have hM : 0 ≤ M := by simpa using (norm_nonneg _).trans (hb 0)
  refine ENNReal.eq_top_of_forall_nnreal_le fun R => ?_
  refine FormalMultilinearSeries.le_radius_of_bound _
    (M * Real.sqrt (Real.exp ((R : ℝ) ^ 2))) fun n => ?_
  change ‖ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (b n)‖ * (R : ℝ) ^ n ≤ _
  rw [ContinuousMultilinearMap.norm_mkPiRing]
  calc ‖b n‖ * (R : ℝ) ^ n ≤ M / Real.sqrt (n ! : ℝ) * (R : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right (hb n) (by positivity)
    _ = M * ((R : ℝ) ^ n / Real.sqrt (n ! : ℝ)) := by ring
    _ ≤ M * Real.sqrt (Real.exp ((R : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (pow_div_sqrt_factorial_le R.2 n) hM

theorem sum_mkPiRing_eq_tsum (b : ℕ → F) (z : ℂ) :
    FormalMultilinearSeries.sum
      (fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (b n) :
        FormalMultilinearSeries ℂ ℂ F) z = ∑' n, z ^ n • b n := by
  simp [FormalMultilinearSeries.sum, ContinuousMultilinearMap.mkPiRing_apply]

/-- With `‖bₙ‖ ≤ M / √n!`, the series `∑ ‖zⁿ bₙ‖` converges for every `z`. -/
theorem summable_norm_pow_smul_of_norm_le {b : ℕ → F} {M : ℝ}
    (hb : ∀ n, ‖b n‖ ≤ M / Real.sqrt (n ! : ℝ)) (z : ℂ) :
    Summable fun n => ‖z ^ n • b n‖ := by
  have h := FormalMultilinearSeries.summable_norm_apply
    (fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (b n) :
      FormalMultilinearSeries ℂ ℂ F) (x := z)
    (by rw [radius_mkPiRing_eq_top_of_norm_le hb]; exact Metric.mem_eball.mpr (edist_lt_top _ _))
  simpa [ContinuousMultilinearMap.mkPiRing_apply, Fin.prod_const] using h

/-- With `‖bₙ‖ ≤ M / √n!`, the function `z ↦ ∑ zⁿ bₙ` is entire. -/
theorem differentiable_tsum_pow_smul_of_norm_le [CompleteSpace F] {b : ℕ → F} {M : ℝ}
    (hb : ∀ n, ‖b n‖ ≤ M / Real.sqrt (n ! : ℝ)) :
    Differentiable ℂ fun z : ℂ => ∑' n, z ^ n • b n := by
  let P : FormalMultilinearSeries ℂ ℂ F :=
    fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (b n)
  have hP : P.radius = ⊤ := radius_mkPiRing_eq_top_of_norm_le hb
  have hball := P.hasFPowerSeriesOnBall (by rw [hP]; exact ENNReal.zero_lt_top)
  rw [hP] at hball
  have hsum : P.sum = fun z : ℂ => ∑' n, z ^ n • b n := funext (sum_mkPiRing_eq_tsum b)
  rw [hsum] at hball
  intro z
  exact hball.differentiableOn.differentiableAt
    (Metric.isOpen_eball.mem_nhds (Metric.mem_eball.mpr (edist_lt_top _ _)))

/-- **The factorial powers in `ℓ¹`.** There is a holomorphic map `q : ℂ → ℓ¹` with coordinates
`q(z)ₖ = zᵏ / √k!`. -/
theorem exists_differentiable_lp_one_factorialPowers :
    ∃ q : ℂ → lp (fun _ : ℕ => ℂ) 1, Differentiable ℂ q ∧
      ∀ z k, q z k = z ^ k * ((Real.sqrt (k ! : ℝ))⁻¹ : ℝ) := by
  let w : ℕ → ℂ := fun k => ((Real.sqrt (k ! : ℝ))⁻¹ : ℝ)
  have hw (k : ℕ) : ‖w k‖ ≤ 1 / Real.sqrt (k ! : ℝ) := by
    simp [w, Complex.norm_real, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hmem (z : ℂ) : Memℓp (fun k => z ^ k * w k) 1 := by
    apply memℓp_gen
    simpa [smul_eq_mul] using summable_norm_pow_smul_of_norm_le hw z
  let q : ℂ → lp (fun _ : ℕ => ℂ) 1 := fun z => ⟨fun k => z ^ k * w k, hmem z⟩
  have hb (k : ℕ) : ‖lp.single (E := fun _ : ℕ => ℂ) 1 k (w k)‖ ≤ 1 / Real.sqrt (k ! : ℝ) := by
    rw [lp.norm_single zero_lt_one]
    exact hw k
  have hq : q = fun z => ∑' n, z ^ n • lp.single (E := fun _ : ℕ => ℂ) 1 n (w n) := by
    funext z
    have h := lp.hasSum_single (p := 1) ENNReal.one_ne_top (q z)
    refine (HasSum.tsum_eq ?_).symm
    convert h using 2 with n
    rw [← lp.single_smul]
    rfl
  refine ⟨q, ?_, fun z k => rfl⟩
  rw [hq]
  exact differentiable_tsum_pow_smul_of_norm_le hb

/-- For `p ∈ ℓ¹`, the coefficients `pₖ / √k!` satisfy the factorial bound with `M = ‖p‖`. -/
theorem norm_factorialWeight_mul_le (p : lp (fun _ : ℕ => ℂ) 1) (k : ℕ) :
    ‖(((Real.sqrt (k ! : ℝ))⁻¹ : ℝ) : ℂ) * p k‖ ≤ ‖p‖ / Real.sqrt (k ! : ℝ) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr
    (Real.sqrt_nonneg _)), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm one_ne_zero p k)
    (inv_nonneg.mpr (Real.sqrt_nonneg _))

/-- For `p ∈ ℓ¹` the series `∑ₖ zᵏ pₖ / √k!` converges absolutely. -/
theorem summable_factorialWeighted (p : lp (fun _ : ℕ => ℂ) 1) (z : ℂ) :
    Summable fun k => z ^ k * ((((Real.sqrt (k ! : ℝ))⁻¹ : ℝ) : ℂ) * p k) := by
  have h := summable_norm_pow_smul_of_norm_le (norm_factorialWeight_mul_le p) z
  exact (h.of_norm).congr fun k => by simp [smul_eq_mul]

/-- On `‖z‖ ≤ R`, the factorial-weighted sum is bounded by `√(exp R²)` times the `ℓ¹` norm. -/
theorem norm_tsum_factorialWeighted_le (p : lp (fun _ : ℕ => ℂ) 1) {z : ℂ} {R : ℝ}
    (hz : ‖z‖ ≤ R) :
    ‖∑' k, z ^ k * ((((Real.sqrt (k ! : ℝ))⁻¹ : ℝ) : ℂ) * p k)‖ ≤
      Real.sqrt (Real.exp (R ^ 2)) * ‖p‖ := by
  let v : ℕ → ℂ := fun k => z ^ k * ((((Real.sqrt (k ! : ℝ))⁻¹ : ℝ) : ℂ) * p k)
  let C := Real.sqrt (Real.exp (R ^ 2))
  have hv (k : ℕ) : ‖v k‖ ≤ C * ‖p k‖ := by
    change ‖z ^ k * ((((Real.sqrt (k ! : ℝ))⁻¹ : ℝ) : ℂ) * p k)‖ ≤ C * ‖p k‖
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [← mul_assoc, ← div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz k)
      (Real.sqrt_nonneg _)).trans (pow_div_sqrt_factorial_le ((norm_nonneg _).trans hz) k)
  have hp := lp.hasSum_norm (p := 1) (by simp) p
  have hp' : HasSum (fun k => ‖p k‖) ‖p‖ := by simpa using hp
  have hC := hp'.mul_left C
  have hnorm := Summable.of_nonneg_of_le (fun k => norm_nonneg (v k)) hv hC.summable
  calc
    ‖∑' k, v k‖ ≤ ∑' k, ‖v k‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' k, C * ‖p k‖ := hnorm.tsum_le_tsum hv hC.summable
    _ = C * ‖p‖ := hC.tsum_eq

/-- For `p ∈ ℓ¹` the function `t ↦ ∑ₖ tᵏ pₖ / √k!` on `ℝ` is smooth. -/
theorem contDiff_factorialWeighted (p : lp (fun _ : ℕ => ℂ) 1) :
    ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ =>
      ∑' k, (t : ℂ) ^ k * ((((Real.sqrt (k ! : ℝ))⁻¹ : ℝ) : ℂ) * p k) := by
  have hd := differentiable_tsum_pow_smul_of_norm_le (norm_factorialWeight_mul_le p)
  have hc : ContDiff ℂ (⊤ : ℕ∞) fun z : ℂ =>
      ∑' k, z ^ k • ((((Real.sqrt (k ! : ℝ))⁻¹ : ℝ) : ℂ) * p k) := hd.contDiff
  have := (hc.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff
  simpa [Function.comp_def, smul_eq_mul] using this

/-- Pairing the factorial powers with the factorial weights gives the exponential:
`∑ₖ tᵏ (zᵏ / √k!) / √k! = exp (t z)`. -/
theorem tsum_factorialWeighted_factorialPowers (t z : ℂ) :
    ∑' k, t ^ k * ((((Real.sqrt (k ! : ℝ))⁻¹ : ℝ) : ℂ) *
      (z ^ k * (((Real.sqrt (k ! : ℝ))⁻¹ : ℝ) : ℂ))) = Complex.exp (t * z) := by
  have hterm (k : ℕ) : t ^ k * ((((Real.sqrt (k ! : ℝ))⁻¹ : ℝ) : ℂ) *
      (z ^ k * (((Real.sqrt (k ! : ℝ))⁻¹ : ℝ) : ℂ))) = (t * z) ^ k / k ! := by
    have hs : (((Real.sqrt (k ! : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (k ! : ℝ))⁻¹ : ℝ) : ℂ) =
        ((k ! : ℂ))⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
      push_cast
      rfl
    rw [mul_pow, div_eq_mul_inv, ← hs]
    ring
  simp_rw [hterm]
  rw [Complex.exp_eq_exp_ℂ]
  exact (NormedSpace.expSeries_div_hasSum_exp (t * z)).tsum_eq

end Langlands.Analysis.HolomorphicFamily
