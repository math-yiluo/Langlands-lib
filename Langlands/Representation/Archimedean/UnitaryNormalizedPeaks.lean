import Langlands.Representation.Archimedean.UnitaryConvolutionDegree
import Langlands.Representation.Archimedean.UnitaryPolynomialPeakMoment

/-! # Normalized central polynomial peaks on the unitary group -/

noncomputable section

open MeasureTheory
open scoped Matrix.Norms.Operator NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean.UnitaryFinitePolynomial

open UnitaryPolynomialPeak

local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "M" n:max => Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ}

private theorem norm_sub_one_le_distSq_sqrt (x : U n) :
    ‖(x : M n) - 1‖ ≤ (n : ℝ) * Real.sqrt (distSq x 1) := by
  let d := Real.sqrt (distSq x 1)
  let D : ℝ≥0 := ⟨(n : ℝ) * d, by positivity⟩
  change ‖(x : M n) - 1‖ ≤ (D : ℝ)
  rw [Matrix.linfty_opNorm_def]
  refine NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ => NNReal.coe_le_coe.mp ?_)
  rw [NNReal.coe_sum]
  change ∑ j : Fin n, ‖((x : M n) - 1) i j‖ ≤ (n : ℝ) * d
  calc
    _ ≤ ∑ _j : Fin n, d := by
      refine Finset.sum_le_sum fun j _ => ?_
      let A := (x : M n) - 1
      have hij : ‖A i j‖ ^ 2 ≤ distSq x 1 := by
        rw [distSq_eq_sum]
        exact (Finset.single_le_sum (f := fun k : Fin n => ‖A k j‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans
          (Finset.single_le_sum (f := fun k : Fin n => ∑ l : Fin n, ‖A l k‖ ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j))
      simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hij
    _ = _ := by simp

private theorem trace_conj_inv_re (x y : U n) :
    (Matrix.trace (↑(x * (x * y)⁻¹) : M n)).re = (Matrix.trace y.val).re := by
  rw [mul_inv_rev, Submonoid.coe_mul, Submonoid.coe_mul, ← mul_assoc, Matrix.trace_mul_comm,
    ← mul_assoc, ← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one, one_mul]
  exact trace_star_re y.val

private def peak (B : ℝ) : C(U n, ℂ) :=
  (algebraMap ℂ C(U n, ℂ) ((1 - (n : ℝ) / B : ℝ) : ℂ)) +
    ((2 * (B : ℂ))⁻¹) • ∑ i : Fin n, (coord n (Sum.inl (i, i)) + coord n (Sum.inr (i, i)))

private theorem peak_apply (B : ℝ) (x : U n) :
    peak B x = (polynomialPeak B x : ℂ) := by
  have hentry (z : ℂ) : z + star z = (2 * z.re : ℝ) := by
    apply Complex.ext <;> simp [two_mul]
  unfold peak polynomialPeak
  rw [distSq_one_eq_trace]
  simp only [ContinuousMap.add_apply, algebraMap_apply, ContinuousMap.smul_apply, smul_eq_mul,
    ContinuousMap.sum_apply, coord_inl_apply, coord_inr_apply, hentry, ← Complex.ofReal_sum,
    ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_inv]
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, ← Finset.mul_sum]
  push_cast
  field_simp
  ring

private theorem peak_linear (B : ℝ) : (peak (n := n) B : U n → ℂ) ∈ linearSpan n := by
  let P : C(U n, ℂ) →ₗ[ℂ] (U n → ℂ) := ContinuousMap.coeFnLinearMap ℂ
  change P (peak B) ∈ linearSpan n
  unfold peak
  rw [map_add, map_smul, map_sum]
  apply Submodule.add_mem
  · rw [Algebra.algebraMap_eq_smul_one, map_smul, show P 1 = 1 from rfl]
    exact Submodule.smul_mem _ _ (one_le_linearSpan (Submodule.one_le.mp le_rfl))
  · apply Submodule.smul_mem
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_add]
    exact Submodule.add_mem _ (coord_mem_linearSpan (Sum.inl (i, i))) (coord_mem_linearSpan (Sum.inr (i, i)))

/-- Polynomial peaks of degree `t^4` give normalized central convolution kernels
with row-sum first moment bounded by a constant times `1/t`. -/
def UnitaryNormalizedPeaksStatement : Prop :=
  ∀ (n : ℕ) [MeasurableSpace (U n)] [BorelSpace (U n)] [MeasurableMul (U n)]
    (μ : Measure (U n)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsInvInvariant],
    0 < n → ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ, 0 < t →
      ∃ w : C(U n, ℂ), w ∈ continuousDegree n (t ^ 4) ∧
        (∀ k : U n, 0 ≤ (w k).re ∧ w k = ((w k).re : ℂ)) ∧
        (∫ k, (w k).re ∂μ) = 1 ∧
        (∫ k, ‖(k : M n) - 1‖ * (w k).re ∂μ) ≤ C / (t : ℝ) ∧
        ∀ (u : C(U n, ℂ)) (x : U n), leftConvolution μ w u x = ∫ k, w k * u (x * k) ∂μ

theorem unitaryNormalizedPeaks : UnitaryNormalizedPeaksStatement := by
  intro n _ _ _ μ _ _ _ hn
  obtain ⟨B, hB, hBn, hBnd⟩ := exists_polynomialPeak_parameter n
  obtain ⟨A, hA, hmoment⟩ := unitaryPolynomialPeakMoment n μ B hn hB hBn hBnd
  refine ⟨n * A, by positivity, fun t ht => ?_⟩
  let q (x : U n) := polynomialPeak B x ^ (t ^ 4)
  let Z := ∫ x, q x ∂μ
  obtain ⟨hZ, hM⟩ := hmoment t ht
  have hZ' : 0 < Z := hZ
  let w : C(U n, ℂ) := ((Z : ℂ)⁻¹) • (peak B) ^ (t ^ 4)
  have hw (x : U n) : w x = ((q x / Z : ℝ) : ℂ) := by
    simp only [w, ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.pow_apply,
      peak_apply, q]
    rw [Complex.ofReal_div, Complex.ofReal_pow, div_eq_mul_inv, mul_comm]
  have hwRe (x : U n) : (w x).re = q x / Z := by rw [hw, Complex.ofReal_re]
  have hq (y : U n) : 0 ≤ q y := by
    apply pow_nonneg
    unfold polynomialPeak
    have hbe := (div_le_iff₀ (by positivity : 0 < 2 * B)).2 (hBnd y |>.trans (by linarith) :
      distSq y 1 ≤ 1 * (2 * B))
    linarith
  have hwDegree : w ∈ continuousDegree n (t ^ 4) := by
    apply mem_continuousDegree.mpr
    change (((Z : ℂ)⁻¹) • (peak B : U n → ℂ) ^ (t ^ 4)) ∈ (linearSpan n) ^ (t ^ 4)
    exact Submodule.smul_mem _ _ (Submodule.pow_mem_pow _ (peak_linear B) _)
  have hwPos (x : U n) : 0 ≤ (w x).re ∧ w x = ((w x).re : ℂ) := by
    rw [hwRe]
    exact ⟨div_nonneg (hq x) hZ'.le, hw x⟩
  have hmass : (∫ y, (w y).re ∂μ) = 1 := by
    simp_rw [hwRe, integral_div]
    change Z / Z = _
    exact div_self hZ'.ne'
  have hkernel (x y : U n) : w (x * (x * y)⁻¹) = w y := by
    rw [hw, hw]
    simp only [q, polynomialPeak, distSq_one_eq_trace, trace_conj_inv_re]
  refine ⟨w, hwDegree, hwPos, hmass, ?_, ?_⟩
  · have hcont : Continuous fun k : U n => ‖(k : M n) - 1‖ * (w k).re :=
      ((continuous_subtype_val.sub continuous_const).norm).mul (Complex.continuous_re.comp w.continuous)
    have hcont' : Continuous fun k : U n => (n : ℝ) * (Real.sqrt (distSq k 1) * q k / Z) :=
      continuous_const.mul ((continuous_distSq_one.sqrt.mul
        ((continuous_polynomialPeak B).pow _)).div_const _)
    calc
      _ ≤ ∫ k, (n : ℝ) * (Real.sqrt (distSq k 1) * q k / Z) ∂μ := by
        refine integral_mono (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (hcont'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) fun k => ?_
        rw [hwRe, mul_div_assoc, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (norm_sub_one_le_distSq_sqrt k) (div_nonneg (hq k) hZ'.le)
      _ ≤ _ := by
        rw [integral_const_mul, integral_div]
        exact (mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg n)).trans_eq (by ring)
  · intro u x
    rw [leftConvolution_apply_kernel, ← integral_mul_left_eq_self
      (fun k => u k * w (x * k⁻¹)) x]
    simp only [hkernel, mul_comm]

/-- A bound for the loss in supremum norm under a normalized convolution
from uniform bounds on right differences and the kernel's first moment. -/
theorem norm_leftConvolution_sub_le_of_shift
    [MeasurableSpace (U n)] [BorelSpace (U n)] [MeasurableMul (U n)]
    (μ : Measure (U n)) [IsProbabilityMeasure μ] {w u : C(U n, ℂ)}
    (hPos : ∀ k : U n, 0 ≤ (w k).re ∧ w k = ((w k).re : ℂ))
    (hMass : (∫ k, (w k).re ∂μ) = 1)
    (hRight : ∀ x : U n, leftConvolution μ w u x = ∫ k, w k * u (x * k) ∂μ)
    {L B : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hMom : (∫ k, ‖(k : M n) - 1‖ * (w k).re ∂μ) ≤ B)
    (hDiff : ∀ x k : U n, ‖u (x * k) - u x‖ ≤ L * ‖(k : M n) - 1‖) :
    ‖leftConvolution μ w u - u‖ ≤ L * B := by
  have hW : (∫ k, w k ∂μ) = 1 := by
    calc
      _ = ∫ k, ((w k).re : ℂ) ∂μ := integral_congr_ae (Filter.Eventually.of_forall fun k => (hPos k).2)
      _ = 1 := by rw [integral_complex_ofReal, hMass, Complex.ofReal_one]
  apply (ContinuousMap.norm_le _ (mul_nonneg hL hB)).mpr
  intro x
  have hconst : (∫ k, w k * u x ∂μ) = u x := by rw [integral_mul_const, hW, one_mul]
  have hC : Continuous (fun k : U n => w k * u (x * k)) :=
    w.continuous.mul (u.continuous.comp (continuous_const.mul continuous_id))
  have hI : Integrable (fun k : U n => w k * u (x * k)) μ :=
    hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI' : Integrable (fun k : U n => w k * u x) μ :=
    (w.continuous.mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hD (k : U n) : ‖w k * u (x * k) - w k * u x‖ ≤ L * (‖(k : M n) - 1‖ * (w k).re) := by
    have hk := hPos k
    have hnorm : ‖w k‖ = (w k).re := by
      calc
        ‖w k‖ = ‖((w k).re : ℂ)‖ := congrArg norm hk.2
        _ = _ := by rw [Complex.norm_real, Real.norm_of_nonneg hk.1]
    rw [← mul_sub, norm_mul, hnorm]
    exact (mul_le_mul_of_nonneg_left (hDiff x k) hk.1).trans_eq (by ring)
  have hC' : Continuous (fun k : U n => L * (‖(k : M n) - 1‖ * (w k).re)) :=
    continuous_const.mul (((continuous_subtype_val.sub continuous_const).norm).mul
      (Complex.continuous_re.comp w.continuous))
  rw [ContinuousMap.sub_apply, hRight, ← hconst, ← integral_sub hI hI']
  calc
    _ ≤ ∫ k, ‖w k * u (x * k) - w k * u x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ k, L * (‖(k : M n) - 1‖ * (w k).re) ∂μ :=
      integral_mono (hI.sub hI').norm
        (hC'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hD
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hMom hL

end Langlands.Archimedean.UnitaryFinitePolynomial
