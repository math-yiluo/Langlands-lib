import Langlands.Representation.Archimedean.SpecialLinearCasimir
import Langlands.Shimura.PEL.HarrisKottwitzDetOneProductCurves
import Langlands.Shimura.PEL.HarrisKottwitzProductCoverRepresentations

/-! # Scalar and traceless parts of the Harris exponential -/

noncomputable section

open Langlands.Archimedean NormedSpace
open scoped BigOperators Matrix.Norms.L2Operator

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

variable {n : ℕ} {I : Type*} [DecidableEq I] {d : I}

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "rankAt" i => harrisPositiveRank n d i

private theorem harrisRealForm_skewAdjoint (Y : HarrisUnitaryLieAlgebra n I)
    (hY : Y ∈ harrisUnitaryRealForm n I d) (i : I) :
    signatureAdjoint n (rankAt i) (Y.matrices i) = -(Y.matrices i) := by
  change Y.matrices + harrisArchimedeanInvolution n I d Y.matrices = 0 at hY
  exact eq_neg_of_add_eq_zero_right (congrFun hY i)

private theorem star_traceScalar {r : ℕ} (X : Mat) (hX : signatureAdjoint n r X = -X) :
    star (X.trace / (n : ℂ)) = -(X.trace / (n : ℂ)) := by
  have h := trace_signatureAdjoint r X
  rw [hX, Matrix.trace_neg] at h
  change starRingEnd ℂ (X.trace / (n : ℂ)) = _
  rw [map_div₀, map_natCast, starRingEnd_apply, ← h, neg_div]

private theorem signatureAdjoint_scalar (r : ℕ) (w : ℂ) :
    signatureAdjoint n r (w • (1 : Mat)) = star w • (1 : Mat) := by
  simp only [signatureAdjoint_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Matrix.mul_smul, Matrix.smul_mul, mul_one, signatureMatrix_sq]

/-- Take the traceless projection of a Harris real direction in each signature Lie algebra. -/
def harrisTracelessRealProjection (Y : HarrisUnitaryLieAlgebra n I)
    (hY : Y ∈ harrisUnitaryRealForm n I d) : HarrisDetOneProductRealLie n d :=
  fun i =>
    ⟨(harrisTracelessLieProjection Y i).val, by
      have h := harrisRealForm_skewAdjoint Y hY i
      refine ⟨?_, (harrisTracelessLieProjection Y i).property⟩
      change signatureAdjoint n (rankAt i) (slProjection ℂ (Fin n) (Y.matrices i) : Mat) = _
      simp only [harrisTracelessLieProjection, LieHom.coe_mk, val_slProjection, Fintype.card_fin]
      rw [map_sub (signatureAdjoint n (rankAt i)).linear, h, signatureAdjoint_scalar,
        star_traceScalar _ h, neg_smul, neg_sub, sub_neg_eq_add, add_comm, sub_eq_add_neg]⟩

theorem harrisTracelessRealProjection_matrix (Y : HarrisUnitaryLieAlgebra n I)
    (hY : Y ∈ harrisUnitaryRealForm n I d) (i : I) :
    (harrisTracelessRealProjection Y hY i).val =
      Y.matrices i - ((Y.matrices i).trace / (n : ℂ)) • 1 := by
  change (slProjection ℂ (Fin n) (Y.matrices i) : Mat) = _
  rw [val_slProjection, Fintype.card_fin]

/-- At each place the imaginary trace divided by the matrix size generates the scalar circle. -/
def harrisTraceCircleCurve (Y : HarrisUnitaryLieAlgebra n I) (t : ℝ) : I → Circle :=
  fun i => Circle.exp (t * ((Y.matrices i).trace / (n : ℂ)).im)

private theorem complex_eq_im_mul_I {w : ℂ} (hw : star w = -w) :
    w = (w.im : ℂ) * Complex.I := by
  apply Complex.ext
  · have h := congrArg Complex.re hw
    change (starRingEnd ℂ w).re = (-w).re at h
    simp only [Complex.conj_re, Complex.neg_re] at h
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
      mul_zero, zero_mul, sub_zero]
    linarith
  · simp

private theorem signatureCircleScalar_exp_matrix (r : ℕ) {w : ℂ} (hw : star w = -w) (t : ℝ) :
    (signatureCircleScalar n r (Circle.exp (t * w.im))).val.val = exp (t • (w • (1 : Mat))) := by
  change algebraMap ℂ Mat (Circle.exp (t * w.im) : ℂ) = _
  rw [Circle.coe_exp, Complex.exp_eq_exp_ℂ,
    show (↑(t * w.im) : ℂ) * Complex.I = (t : ℂ) * w by
      rw [Complex.ofReal_mul, mul_assoc, ← complex_eq_im_mul_I hw]]
  rw [map_exp (algebraMap ℂ Mat) (continuous_algebraMap ℂ Mat),
    Algebra.algebraMap_eq_smul_one, ← smul_assoc]
  rfl

/-- The Harris exponential factors as the scalar trace curve times the determinant-one
exponential of the traceless projection. -/
theorem harrisSignatureCentralCover_expCurve (Y : HarrisUnitaryLieAlgebra n I)
    (hY : Y ∈ harrisUnitaryRealForm n I d) (t : ℝ) :
    harrisSignatureCentralCover n d
        (harrisTraceCircleCurve Y t, harrisDetOneProductExpCurve d
          (harrisTracelessRealProjection Y hY) t) =
      harrisUnitaryExpCurve Y hY t := by
  apply (harrisSignatureProductEquiv n d).injective
  funext i
  rw [harrisSignatureCentralCover_component, signatureUnitaryCentralCover_apply]
  apply Subtype.ext
  apply Units.ext
  let w := (Y.matrices i).trace / (n : ℂ)
  let X := harrisTracelessRealProjection Y hY i
  change (signatureCircleScalar n (rankAt i) (Circle.exp (t * w.im))).val.val *
    (signatureDetOneLieCurve (rankAt i) X t).val.val.val = exp (t • Y.matrices i)
  rw [signatureCircleScalar_exp_matrix _ (star_traceScalar _ (harrisRealForm_skewAdjoint Y hY i)),
    signatureDetOneLieCurve_matrix]
  have hscalar : t • (w • (1 : Mat)) = algebraMap ℂ Mat ((t : ℂ) * w) := by
    rw [Algebra.algebraMap_eq_smul_one, ← smul_assoc]
    rfl
  have hc : Commute (t • (w • (1 : Mat))) (t • X.val) := by
    rw [hscalar]
    exact Algebra.commutes _ _
  rw [← Matrix.exp_add_of_commute _ _ hc]
  congr 1
  change t • (w • (1 : Mat)) + t • (harrisTracelessRealProjection Y hY i).val = _
  rw [harrisTracelessRealProjection_matrix, ← smul_add]
  congr 1
  change w • (1 : Mat) + (Y.matrices i - w • 1) = Y.matrices i
  abel

omit [DecidableEq I] in
@[simp] theorem harrisTraceCircleCurve_zero (Y : HarrisUnitaryLieAlgebra n I) :
    harrisTraceCircleCurve Y 0 = 1 := by
  funext i
  simp only [harrisTraceCircleCurve, zero_mul, Circle.exp_zero, Pi.one_apply]

@[simp] theorem harrisDetOneProductExpCurve_zero (X : HarrisDetOneProductRealLie n d) :
    harrisDetOneProductExpCurve d X 0 = 1 := by
  funext i
  apply Subtype.ext
  apply Subtype.ext
  apply Units.ext
  change (signatureDetOneLieCurve (rankAt i) (X i) 0).val.val.val = 1
  rw [signatureDetOneLieCurve_matrix, zero_smul, exp_zero]

/-- The derivative of the scalar power character along a Harris trace circle curve. -/
theorem hasDerivAt_harrisTraceCircleCurve_power [Fintype I]
    (Y : HarrisUnitaryLieAlgebra n I) (hY : Y ∈ harrisUnitaryRealForm n I d) (k : I → ℤ) :
    HasDerivAt (fun t : ℝ => ∏ i, (harrisTraceCircleCurve Y t i : ℂ) ^ k i)
      (∑ i, (k i : ℂ) * ((Y.matrices i).trace / (n : ℂ))) 0 := by
  let w := fun i : I => (Y.matrices i).trace / (n : ℂ)
  let s := ∑ i, (k i : ℂ) * w i
  have h (t : ℝ) : ∏ i, (harrisTraceCircleCurve Y t i : ℂ) ^ k i =
      Complex.exp ((t : ℂ) * s) := by
    rw [show (t : ℂ) * s = ∑ i, (k i : ℂ) * ((t : ℂ) * w i) by
      simp only [s, Finset.mul_sum, mul_left_comm (t : ℂ)]]
    rw [Complex.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    rw [Complex.exp_int_mul]
    congr 1
    change Complex.exp (↑(t * (w i).im) * Complex.I) = Complex.exp ((t : ℂ) * w i)
    rw [Complex.ofReal_mul, mul_assoc,
      ← complex_eq_im_mul_I (star_traceScalar _ (harrisRealForm_skewAdjoint Y hY i))]
  simp only [h, Complex.exp_eq_exp_ℂ]
  change HasDerivAt (fun t : ℝ => exp (t • s)) s 0
  simpa only [zero_smul, exp_zero, one_mul] using hasDerivAt_exp_smul_const s (0 : ℝ)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Differentiating a full Harris orbit along its scalar and determinant-one curves adds the
scalar derivative to the derivative of the determinant-one action. -/
theorem hasDerivAt_harrisUnitaryExpCurve_of_cover
    (π : HarrisUnitaryGroup n I d →* (V →L[ℂ] V)) (c : (I → Circle) →* ℂ)
    (hscalar : ∀ z x, π (harrisSignatureCircleScalar n d z) x = c z • x)
    (Y : HarrisUnitaryLieAlgebra n I) (hY : Y ∈ harrisUnitaryRealForm n I d)
    (x x' : V) (a : ℂ)
    (hc : HasDerivAt (fun t : ℝ => c (harrisTraceCircleCurve Y t)) a 0)
    (hx : HasDerivAt (fun t : ℝ => harrisDetOneProductRestrict π
      (harrisDetOneProductExpCurve d (harrisTracelessRealProjection Y hY) t) x) x' 0) :
    HasDerivAt (fun t : ℝ => π (harrisUnitaryExpCurve Y hY t) x) (x' + a • x) 0 := by
  have hact (t : ℝ) :
      π (harrisUnitaryExpCurve Y hY t) x = c (harrisTraceCircleCurve Y t) •
        harrisDetOneProductRestrict π (harrisDetOneProductExpCurve d
          (harrisTracelessRealProjection Y hY) t) x := by
    rw [← harrisSignatureCentralCover_expCurve Y hY t]
    exact harrisSignatureCentralCover_action_apply π hscalar _ _ _
  simp only [hact]
  simpa only [harrisTraceCircleCurve_zero, harrisDetOneProductExpCurve_zero,
    map_one, one_apply_eq_self, one_smul] using hc.fun_smul hx

end Langlands.Shimura.KottwitzReal
