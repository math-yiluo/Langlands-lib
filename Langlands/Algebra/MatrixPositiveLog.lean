import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The real matrix logarithm on positive definite matrices -/

noncomputable section

open Filter Matrix NormedSpace
open scoped ContDiff MatrixOrder Matrix.Norms.L2Operator Topology

namespace Langlands.MatrixPositiveLog

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix ι ι ℝ

/-- Diagonal matrices in a unitary basis, as a real algebra homomorphism. -/
def conjDiagonal (U : unitary Mat) : (ι → ℝ) →ₐ[ℝ] Mat :=
  (Unitary.conjStarAlgAut ℝ Mat U).toAlgEquiv.toAlgHom.comp (diagonalAlgHom ℝ)

theorem norm_conjDiagonal (U : unitary Mat) (v : ι → ℝ) :
    ‖conjDiagonal U v‖ = ‖v‖ := by
  change ‖Unitary.conjStarAlgAut ℝ Mat U (diagonal v)‖ = ‖v‖
  rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]

theorem eq_conjDiagonal {M : Mat} (hM : M.IsHermitian) :
    M = conjDiagonal hM.eigenvectorUnitary hM.eigenvalues := by
  simpa [conjDiagonal] using hM.spectral_theorem

theorem log_eq_conjDiagonal {M : Mat} (hM : M.IsHermitian) :
    CFC.log M = conjDiagonal hM.eigenvectorUnitary (Real.log ∘ hM.eigenvalues) := by
  rw [CFC.log, hM.cfc_eq]
  simp [Matrix.IsHermitian.cfc, conjDiagonal]

theorem eigenvalues_pos {M : Mat} (hM : IsStrictlyPositive M) (i : ι) :
    0 < hM.isSelfAdjoint.isHermitian.eigenvalues i := by
  let h := hM.isSelfAdjoint.isHermitian
  have hi := h.eigenvalues_mem_spectrum_real i
  refine lt_of_le_of_ne (spectrum_nonneg_of_nonneg hM.nonneg hi) ?_
  intro hz
  rw [← hz] at hi
  exact spectrum.zero_notMem ℝ hM.isUnit hi

/-- The exponential of a scaled logarithm is diagonal with the corresponding real powers. -/
theorem exp_smul_log_eq_conjDiagonal {M : Mat} (hM : IsStrictlyPositive M) (t : ℝ) :
    exp (t • CFC.log M) =
      conjDiagonal hM.isSelfAdjoint.isHermitian.eigenvectorUnitary
        (fun i => hM.isSelfAdjoint.isHermitian.eigenvalues i ^ t) := by
  let h := hM.isSelfAdjoint.isHermitian
  let D := conjDiagonal h.eigenvectorUnitary
  change exp (t • CFC.log M) = D _
  rw [log_eq_conjDiagonal h, ← map_smul D, ← map_exp D D.toLinearMap.continuous_of_finiteDimensional]
  congr 1
  funext i
  rw [Pi.coe_exp, ← Real.exp_eq_exp_ℝ, Real.rpow_def_of_pos (eigenvalues_pos hM i)]
  simp [mul_comm]

private def logCoeff (n : ℕ) : ℝ := -((n : ℝ)⁻¹)

private theorem one_le_logSeries_radius :
    1 ≤ (FormalMultilinearSeries.ofScalars Mat logCoeff).radius := by
  apply (FormalMultilinearSeries.ofScalars Mat logCoeff).le_radius_of_bound (r := 1) 1
  intro n
  simp only [NNReal.coe_one, one_pow, mul_one]
  cases n with
  | zero =>
    simp [logCoeff]
  | succ n =>
    refine (FormalMultilinearSeries.ofScalars_norm_le Mat logCoeff _ (Nat.succ_pos n)).trans ?_
    rw [logCoeff, norm_neg, norm_inv, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))

private theorem hasSum_logCoeff {x : ℝ} (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ => logCoeff n • x ^ n) (Real.log (1 - x)) := by
  apply (hasSum_nat_add_iff' (f := fun n : ℕ => logCoeff n • x ^ n)
    (g := Real.log (1 - x)) 1).mp
  simpa [logCoeff, div_eq_mul_inv, mul_comm] using
    (Real.hasSum_pow_div_log_of_abs_lt_one hx).neg

private theorem logSeries_eq_log {M : Mat} (hM : M.IsHermitian)
    (hball : ‖(1 : Mat) - M‖ < 1) :
    (FormalMultilinearSeries.ofScalars Mat logCoeff).sum (1 - M) = CFC.log M := by
  let D := conjDiagonal hM.eigenvectorUnitary
  have hsub : (1 : Mat) - M = D (1 - hM.eigenvalues) := by
    rw [map_sub, map_one, ← eq_conjDiagonal hM]
  have hs : HasSum (fun n : ℕ => logCoeff n • (1 - hM.eigenvalues) ^ n)
      (Real.log ∘ hM.eigenvalues) := by
    apply Pi.hasSum.mpr
    intro i
    have habs : ‖(1 - hM.eigenvalues) i‖ < 1 := by
      rw [hsub, norm_conjDiagonal] at hball
      exact (pi_norm_lt_iff zero_lt_one).mp hball i
    simpa using hasSum_logCoeff habs
  rw [log_eq_conjDiagonal hM, hsub, ← FormalMultilinearSeries.ofScalarsSum,
    FormalMultilinearSeries.ofScalars_sum_eq]
  simpa only [Function.comp_apply, AlgHom.toLinearMap_apply, map_smul, map_pow] using
    (hs.map D.toLinearMap D.toLinearMap.continuous_of_finiteDimensional).tsum_eq

private theorem exists_scale_log_ball {M : Mat} (hM : IsStrictlyPositive M) :
    ∃ c : ℝ, 0 < c ∧ ‖(1 : Mat) - c • M‖ < 1 := by
  let h := hM.isSelfAdjoint.isHermitian
  let D := conjDiagonal h.eigenvectorUnitary
  let c : ℝ := (‖M‖ + 1)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, ?_⟩
  have heq : M = D h.eigenvalues := eq_conjDiagonal h
  have hsub : (1 : Mat) - c • M = D (1 - c • h.eigenvalues) := by
    rw [map_sub, map_one, map_smul, ← heq]
  rw [hsub, norm_conjDiagonal]
  apply (pi_norm_lt_iff zero_lt_one).mpr
  intro i
  have hi : 0 < h.eigenvalues i := eigenvalues_pos hM i
  have hbound : h.eigenvalues i ≤ ‖M‖ := by
    have hnorm := (congrArg norm heq).trans (norm_conjDiagonal h.eigenvectorUnitary h.eigenvalues)
    rw [hnorm, ← Real.norm_of_nonneg hi.le]
    exact norm_le_pi_norm h.eigenvalues i
  have hle : c * h.eigenvalues i ≤ 1 := by
    rw [show c * h.eigenvalues i = h.eigenvalues i / (‖M‖ + 1) by
      simp [c, div_eq_mul_inv, mul_comm]]
    exact (div_le_one (by positivity)).mpr (by linarith)
  change ‖1 - c * h.eigenvalues i‖ < 1
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hle)]
  exact sub_lt_self _ (mul_pos hc hi)

/-- Near a positive definite real matrix, its logarithm agrees on positive definite inputs
with a smooth function on the ambient matrix space. -/
theorem exists_log_extension {M : Mat} (hM : IsStrictlyPositive M) :
    ∃ f : Mat → Mat, ContDiffAt ℝ ∞ f M ∧
      ∀ᶠ N in 𝓝 M, IsStrictlyPositive N → f N = CFC.log N := by
  obtain ⟨c, hc, hball⟩ := exists_scale_log_ball hM
  let p := FormalMultilinearSeries.ofScalars Mat logCoeff
  let shift : Mat → Mat := fun N => 1 - c • N
  have hshift : ContDiff ℝ ∞ shift := by dsimp [shift]; fun_prop
  have hp : ContDiffAt ℝ ∞ p.sum (shift M) := by
    apply AnalyticAt.contDiffAt
    apply p.analyticOnNhd
    apply lt_of_lt_of_le _ (one_le_logSeries_radius (ι := ι))
    rw [edist_dist, dist_zero_right, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hball
  refine ⟨fun N => p.sum (shift N) - algebraMap ℝ Mat (Real.log c),
    (hp.comp M hshift.contDiffAt).sub contDiffAt_const, ?_⟩
  have hn : ∀ᶠ N in 𝓝 M, ‖shift N‖ < 1 :=
    (isOpen_lt (hshift.continuous.norm) continuous_const).mem_nhds hball
  filter_upwards [hn] with N hN hpos
  dsimp [p, shift] at hN ⊢
  rw [logSeries_eq_log (hpos.smul hc).isSelfAdjoint.isHermitian hN, CFC.log_smul' N hc hpos]
  abel

end Langlands.MatrixPositiveLog
