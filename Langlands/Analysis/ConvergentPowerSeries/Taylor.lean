import Langlands.Analysis.ConvergentPowerSeries.Analytic

/-!
# Taylor series of analytic functions of several complex variables

A formal multilinear series `P` on `σ → ℂ` determines a power series in the variables `σ`: the
coefficient of `X^α`, with `|α| = k`, is the sum of the values `P_k (e_{s 0}, …, e_{s (k-1)})`
over the tuples `s` of variables in which each variable `i` occurs `α i` times. Expanding
`P_k (y, …, y)` multilinearly in the standard basis shows that this power series has the same
homogeneous parts as `P`. When `P` has positive radius of convergence the power series converges,
and if `P` is the power series of a function `G` at a point `p`, the evaluation of the power series
agrees with `z ↦ G (p + z)` near the origin. Hence every function analytic at a point is, near
that point, the evaluation of a convergent power series.
-/

open scoped ENNReal NNReal Topology
open MvPowerSeries Finset Filter

namespace Langlands.Analysis.ConvergentPowerSeries

variable {σ : Type*} [Fintype σ]

omit [Fintype σ] in
theorem degree_tupleExponent {k : ℕ} (s : Fin k → σ) : (tupleExponent s).degree = k := by
  simp [tupleExponent, map_sum, Finsupp.degree_single]

open Classical in
/-- The coefficient of `X^α` in degree `k` determined by a formal multilinear series: the sum of
`P_k (e_{s 0}, …, e_{s (k-1)})` over the tuples `s` with exponent `α`. -/
noncomputable def taylorCoeff (P : FormalMultilinearSeries ℂ (σ → ℂ) ℂ) (k : ℕ) (α : σ →₀ ℕ) :
    ℂ :=
  ∑ s ∈ (univ : Finset (Fin k → σ)) with tupleExponent s = α, P k fun j => Pi.single (s j) 1

/-- The power series determined by a formal multilinear series on `σ → ℂ`. -/
noncomputable def ofFormalMultilinearSeries (P : FormalMultilinearSeries ℂ (σ → ℂ) ℂ) :
    MvPowerSeries σ ℂ :=
  fun α => taylorCoeff P α.degree α

theorem coeff_ofFormalMultilinearSeries (P : FormalMultilinearSeries ℂ (σ → ℂ) ℂ)
    (α : σ →₀ ℕ) : coeff α (ofFormalMultilinearSeries P) = taylorCoeff P α.degree α :=
  rfl

/-- Multilinear expansion of `P_k (y, …, y)` in the standard basis. -/
theorem apply_diag_eq_sum_taylorCoeff (P : FormalMultilinearSeries ℂ (σ → ℂ) ℂ) (k : ℕ)
    (y : σ → ℂ) :
    P k (fun _ => y) = ∑ α ∈ degreeFinset σ k, taylorCoeff P k α * monomialValue y α := by
  classical
  have hy : (fun _ : Fin k => y) = fun _ => ∑ i, y i • (Pi.single i 1 : σ → ℂ) := by
    funext _ i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hy, ContinuousMultilinearMap.map_sum]
  simp_rw [ContinuousMultilinearMap.map_smul_univ, prod_tuple_eq_monomialValue, smul_eq_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := degreeFinset σ k)
    (g := tupleExponent) fun s _ => mem_degreeFinset.mpr (degree_tupleExponent s)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [taylorCoeff, Finset.sum_mul]
  refine Finset.sum_congr ?_ fun s hs => ?_
  · ext s
    simp
  · rw [(Finset.mem_filter.mp hs).2, mul_comm]

theorem nnnorm_taylorCoeff_le (P : FormalMultilinearSeries ℂ (σ → ℂ) ℂ) (k : ℕ) :
    ∑ α ∈ degreeFinset σ k, ‖taylorCoeff P k α‖₊ ≤ (Fintype.card σ : ℝ≥0) ^ k * ‖P k‖₊ := by
  classical
  calc ∑ α ∈ degreeFinset σ k, ‖taylorCoeff P k α‖₊
      ≤ ∑ α ∈ degreeFinset σ k, ∑ s ∈ (univ : Finset (Fin k → σ)) with tupleExponent s = α,
          ‖P k fun j => Pi.single (s j) 1‖₊ := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [taylorCoeff]
        refine (nnnorm_sum_le _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr ?_ fun s _ => ?_
        · ext s
          simp
        · congr 2
    _ = ∑ s : Fin k → σ, ‖P k fun j => Pi.single (s j) 1‖₊ :=
        Finset.sum_fiberwise_of_maps_to
          (fun s _ => mem_degreeFinset.mpr (degree_tupleExponent s)) _
    _ ≤ ∑ _s : Fin k → σ, ‖P k‖₊ := by
        refine Finset.sum_le_sum fun s _ => ?_
        refine (ContinuousMultilinearMap.le_opNNNorm _ _).trans (le_of_eq ?_)
        simp [Pi.nnnorm_single]
    _ = (Fintype.card σ : ℝ≥0) ^ k * ‖P k‖₊ := by
        simp [Finset.sum_const, nsmul_eq_mul]

theorem pnorm_const_eq_tsum (ρ : ℝ≥0) (F : MvPowerSeries σ ℂ) :
    pnorm (fun _ => ρ) F =
      ∑' k, ∑ α ∈ degreeFinset σ k, ((‖coeff α F‖₊ * ρ ^ k : ℝ≥0) : ℝ≥0∞) := by
  rw [pnorm, ← ENNReal.tsum_fiberwise _ fun α : σ →₀ ℕ => α.degree]
  refine tsum_congr fun k => ?_
  rw [← coe_degreeFinset, Finset.tsum_subtype' (degreeFinset σ k)
    fun α => ((‖coeff α F‖₊ * monoWeight (fun _ => ρ) α : ℝ≥0) : ℝ≥0∞)]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [monoWeight_const, mem_degreeFinset.mp hα]

/-- The power series of a formal multilinear series with positive radius converges. -/
theorem isConvergent_ofFormalMultilinearSeries {P : FormalMultilinearSeries ℂ (σ → ℂ) ℂ}
    (hP : 0 < P.radius) : IsConvergent (ofFormalMultilinearSeries P) := by
  obtain ⟨R, hR0, hRP⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hP
  obtain ⟨C, hC, hPC⟩ := P.norm_mul_pow_le_of_lt_radius hRP
  set N : ℝ≥0 := 2 * ((Fintype.card σ : ℝ≥0) + 1)
  have hN : 0 < N := by positivity
  set ρ : ℝ≥0 := R / N
  have hρ : 0 < ρ := div_pos (by exact_mod_cast hR0) hN
  have hcardρ : (Fintype.card σ : ℝ≥0) * ρ ≤ R / 2 := by
    rw [show ρ = R / N from rfl, mul_div_assoc', div_le_div_iff₀ hN two_pos]
    have : (Fintype.card σ : ℝ≥0) ≤ Fintype.card σ + 1 := le_self_add
    calc (Fintype.card σ : ℝ≥0) * R * 2 = R * (2 * Fintype.card σ) := by ring
      _ ≤ R * (2 * ((Fintype.card σ : ℝ≥0) + 1)) := by gcongr
  refine IsConvergent.of_le (r := fun _ => ρ) (fun _ => hρ)
    (C := ∑' k : ℕ, ((C.toNNReal * (1 / 2) ^ k : ℝ≥0) : ℝ≥0∞)) ?_ ?_
  · rw [← ENNReal.coe_tsum ((NNReal.summable_geometric (r := 1 / 2) (by norm_num)).mul_left _)]
    exact ENNReal.coe_ne_top
  · rw [pnorm_const_eq_tsum]
    refine ENNReal.tsum_le_tsum fun k => ?_
    rw [← ENNReal.ofNNReal_finsetSum, ENNReal.coe_le_coe]
    calc ∑ α ∈ degreeFinset σ k, ‖coeff α (ofFormalMultilinearSeries P)‖₊ * ρ ^ k
        = (∑ α ∈ degreeFinset σ k, ‖taylorCoeff P k α‖₊) * ρ ^ k := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun α hα => ?_
          rw [coeff_ofFormalMultilinearSeries, mem_degreeFinset.mp hα]
      _ ≤ (Fintype.card σ : ℝ≥0) ^ k * ‖P k‖₊ * ρ ^ k := by
          gcongr
          exact nnnorm_taylorCoeff_le P k
      _ = ‖P k‖₊ * ((Fintype.card σ : ℝ≥0) * ρ) ^ k := by ring
      _ ≤ ‖P k‖₊ * (R / 2) ^ k := by gcongr
      _ = ‖P k‖₊ * R ^ k * (1 / 2) ^ k := by rw [div_eq_mul_one_div R 2, mul_pow, mul_assoc]
      _ ≤ C.toNNReal * (1 / 2) ^ k := by
          refine mul_le_mul_of_nonneg_right ((Real.le_toNNReal_iff_coe_le hC.le).mpr ?_) zero_le
          simpa using hPC k

/-- If `P` is the power series of `G` at `p`, the power series determined by `P` evaluates to
`z ↦ G (p + z)` near the origin. -/
theorem HasFPowerSeriesAt.eval_ofFormalMultilinearSeries_eventuallyEq {G : (σ → ℂ) → ℂ}
    {P : FormalMultilinearSeries ℂ (σ → ℂ) ℂ} {p : σ → ℂ} (hG : HasFPowerSeriesAt G P p) :
    ∀ᶠ z in 𝓝 0, eval (ofFormalMultilinearSeries P) z = G (p + z) := by
  have hF := isConvergent_ofFormalMultilinearSeries hG.radius_pos
  filter_upwards [hF.hasFPowerSeriesAt.eventually_hasSum, hG.eventually_hasSum] with z h₁ h₂
  rw [zero_add] at h₁
  refine h₁.unique ?_
  convert h₂ using 2 with k
  rw [toFormalMultilinearSeries_apply_diag, apply_diag_eq_sum_taylorCoeff]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [coeff_ofFormalMultilinearSeries, mem_degreeFinset.mp hα]

/-- A function analytic at `p` is, near `p`, the evaluation of a convergent power series centred
at `p`. -/
theorem exists_isConvergent_of_analyticAt {G : (σ → ℂ) → ℂ} {p : σ → ℂ}
    (hG : AnalyticAt ℂ G p) :
    ∃ F : MvPowerSeries σ ℂ, IsConvergent F ∧ ∀ᶠ z in 𝓝 0, eval F z = G (p + z) := by
  obtain ⟨P, hP⟩ := hG
  exact ⟨_, isConvergent_ofFormalMultilinearSeries (HasFPowerSeriesAt.radius_pos hP),
    HasFPowerSeriesAt.eval_ofFormalMultilinearSeries_eventuallyEq hP⟩

end Langlands.Analysis.ConvergentPowerSeries
