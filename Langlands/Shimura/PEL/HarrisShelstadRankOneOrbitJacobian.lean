import Langlands.Geometry.Manifold.LinearLieGroup.ProductCoordinates
import Langlands.Shimura.PEL.HarrisShelstadRankOneExponential
import Langlands.Shimura.PEL.HarrisShelstadRankOneFiberCoordinates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! The inverse orbit map in the transverse exponential coordinates of the rank-one model. -/

noncomputable section

open Matrix Filter Langlands.LinearLieGroup
open scoped ContDiff Topology Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

local notation "V" => ℝ × ℂ
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "T" => Fin 2 → ℝ
local notation "U" r:max => signatureUnitary 2 r

/-- The ordered exponentials of the two transverse basis directions. -/
def rankOneTransverseExp (r : ℕ) (x ρ : ℝ) (hρ : ρ ≠ 0) : T → U r :=
  (rankOneUnitaryExp r).prodExp fun i : Fin 2 => rankOneUnitaryLieBasis r x ρ hρ (Fin.natAdd 2 i)

/-- The orbit map of the transverse exponentials, using inverse conjugation. -/
def rankOneTransverseOrbit (r : ℕ) (x ρ : ℝ) (hρ : ρ ≠ 0) (t : T) : V :=
  rankOneAdjointEquiv (rankOneTransverseExp r x ρ hρ t)⁻¹ (x, (ρ : ℂ))

/-- The axial and angular coordinates of the transverse orbit map. -/
def rankOneTransversePolar (r : ℕ) (x ρ : ℝ) (hρ : ρ ≠ 0) (t : T) : T :=
  (LinearEquiv.finTwoArrow ℝ ℝ).symm
    (rankOneFiberPolarCoord (rankOneTransverseOrbit r x ρ hρ t))

/-- The linearization of the axial and angular coordinates at the origin. -/
def rankOnePolarJacobian (r : ℕ) (ρ : ℝ) : T →L[ℝ] T :=
  (Matrix.toLin' (Matrix.diagonal ![2 * rankOneSignatureSign r * ρ, -2])).toContinuousLinearMap

private def transverseMat (r : ℕ) (x ρ : ℝ) (hρ : ρ ≠ 0) (t : T) : Mat :=
  rankOneSignatureMatrix r (rankOneTransverseOrbit r x ρ hρ t)

private theorem transverseMat_eq (r : ℕ) (x ρ : ℝ) (hρ : ρ ≠ 0) (t : T) :
    let P := prodExpVal (fun i : Fin 2 => rankOneLieDirections r x ρ (Fin.natAdd 2 i)) t
    transverseMat r x ρ hρ t =
      signatureAdjoint 2 r P * rankOneSignatureMatrix r (x, (ρ : ℂ)) * P := by
  let g := rankOneTransverseExp r x ρ hρ t
  have hP : g.val.val =
      prodExpVal (fun i : Fin 2 => rankOneLieDirections r x ρ (Fin.natAdd 2 i)) t := by
    simpa only [g, rankOneTransverseExp, (harrisShelstadRankOneLieBases r x ρ hρ).1] using
      (rankOneUnitaryExp r).val_prodExp
        (fun i : Fin 2 => rankOneUnitaryLieBasis r x ρ hρ (Fin.natAdd 2 i)) t
  have he := ((signatureAdjoint 2 r).mem_unitary_iff g.val).mp g.property
  have hi : signatureAdjoint 2 r g.val.val = (g.val⁻¹).val := by
    have hh := congrArg (fun A : Mat => (g.val⁻¹).val * A) he
    simpa only [← mul_assoc, Units.inv_mul, one_mul, mul_one] using hh
  change rankOneSignatureMatrix r (rankOneAdjointEquiv g⁻¹ (x, (ρ : ℂ))) = _
  rw [← hP, hi, rankOneSignatureMatrix_adjointEquiv]
  simp

private def transverseComm (r : ℕ) (x ρ : ℝ) : T →L[ℝ] Mat :=
  let D := ∑ i : Fin 2, (ContinuousLinearMap.proj i : T →L[ℝ] ℝ).smulRight
    (rankOneLieDirections r x ρ (Fin.natAdd 2 i))
  let X := rankOneSignatureMatrix r (x, (ρ : ℂ))
  (ContinuousLinearMap.mul ℝ Mat X).comp D - ((ContinuousLinearMap.mul ℝ Mat).flip X).comp D

set_option maxHeartbeats 450000 in
private theorem hasFDerivAt_transverseMat (r : ℕ) (x ρ : ℝ) (hρ : ρ ≠ 0) :
    HasFDerivAt (transverseMat r x ρ hρ) (transverseComm r x ρ) 0 := by
  let Y : Fin 2 → Mat := fun i => rankOneLieDirections r x ρ (Fin.natAdd 2 i)
  let P := prodExpVal Y
  let D : T →L[ℝ] Mat := ∑ i, (ContinuousLinearMap.proj i : T →L[ℝ] ℝ).smulRight (Y i)
  let X := rankOneSignatureMatrix r (x, (ρ : ℂ))
  let σ := signatureAdjoint 2 r
  have hY (i : Fin 2) : σ (Y i) = -Y i := by
    dsimp only [Y]
    rw [← (harrisShelstadRankOneLieBases r x ρ hρ).1]
    exact (rankOneUnitaryLieBasis r x ρ hρ (Fin.natAdd 2 i)).property.1
  have hD (t : T) : σ (D t) = -D t := by
    simp [D, hY, add_comm]
  have hP : P 0 = 1 := prodExpVal_zero Y
  have hd : HasFDerivAt P D 0 := hasFDerivAt_prodExpVal_zero Y
  have hσ := σ.linear.toContinuousLinearMap.hasFDerivAt.comp (0 : T) hd
  rw [show transverseMat r x ρ hρ = (fun t => σ (P t) * X * P t) from
    funext (transverseMat_eq r x ρ hρ)]
  refine ((hσ.mul_const' X).fun_mul' hd).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro t
  change (σ (P 0) * X) * D t + (σ (D t) * X) * P 0 = X * D t - D t * X
  rw [hP, AlgebraInvolution.apply_one, one_mul, mul_one, hD, neg_mul, sub_eq_add_neg]

private theorem transverseComm_entry (r : ℕ) (x ρ : ℝ) (t : T) :
    transverseComm r x ρ t = rankOneSignatureMatrix r
      (2 * rankOneSignatureSign r * ρ * t 0,
        ↑(-2 * x * t 0) - ↑(2 * ρ * t 1) * Complex.I) := by
  let D : T →L[ℝ] Mat := ∑ i : Fin 2,
    (ContinuousLinearMap.proj i : T →L[ℝ] ℝ).smulRight
      (rankOneLieDirections r x ρ (Fin.natAdd 2 i))
  let X := rankOneSignatureMatrix r (x, (ρ : ℂ))
  have hD : D t = t 0 • rankOneLieDirections r x ρ 2 + t 1 • rankOneLieDirections r x ρ 3 := by
    simp [D]
  change X * D t - D t * X = _
  rw [hD]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [X, rankOneLieDirections, rankOneLieMatrix_entries, rankOneSignatureMatrix,
      Complex.real_smul, Complex.ofReal_mul, mul_add] <;>
    ring_nf <;> simp [Complex.I_sq, map_ofNat] <;> ring

private def axial : Mat →L[ℝ] ℝ :=
  Complex.reCLM.comp (Matrix.entryLinearMap ℝ ℂ 0 0).toContinuousLinearMap

private def offDiagonal : Mat →L[ℝ] ℂ :=
  (Matrix.entryLinearMap ℝ ℂ 0 1).toContinuousLinearMap

private theorem transverseMat_zero (r : ℕ) (x ρ : ℝ) (hρ : ρ ≠ 0) :
    transverseMat r x ρ hρ 0 = rankOneSignatureMatrix r (x, (ρ : ℂ)) := by
  rw [transverseMat_eq, prodExpVal_zero, AlgebraInvolution.apply_one, one_mul, mul_one]

@[simp] theorem rankOneTransverseOrbit_zero (r : ℕ) (x ρ : ℝ) (hρ : ρ ≠ 0) :
    rankOneTransverseOrbit r x ρ hρ 0 = (x, (ρ : ℂ)) :=
  (rankOneSignatureMatrix_injective r) (transverseMat_zero r x ρ hρ)

private theorem transversePolar_eq (r : ℕ) (x ρ : ℝ) (hρ : ρ ≠ 0) (t : T) :
    rankOneTransversePolar r x ρ hρ t =
      ![axial (transverseMat r x ρ hρ t), (offDiagonal (transverseMat r x ρ hρ t)).arg] := by
  simp [rankOneTransversePolar, rankOneFiberPolarCoord, transverseMat, axial, offDiagonal,
    rankOneSignatureMatrix, LinearEquiv.finTwoArrow]

private theorem arg_eq_arctan_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    z.arg = Real.arctan (z.im / z.re) := by
  rw [← Complex.tan_arg, Real.arctan_tan]
  · exact Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hz)
  · exact Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hz)

theorem contDiff_rankOneTransverseOrbit (r : ℕ) (x ρ : ℝ) (hρ : ρ ≠ 0) :
    ContDiff ℝ ∞ (rankOneTransverseOrbit r x ρ hρ) := by
  have hM : ContDiff ℝ ∞ (transverseMat r x ρ hρ) := by
    rw [show transverseMat r x ρ hρ = _ from funext (transverseMat_eq r x ρ hρ)]
    have hP := contDiff_prodExpVal (fun i : Fin 2 => rankOneLieDirections r x ρ (Fin.natAdd 2 i))
    exact (((signatureAdjoint 2 r).linear.toContinuousLinearMap.contDiff.comp hP).mul
      contDiff_const).mul hP
  have h := (axial.contDiff.comp hM).prodMk (offDiagonal.contDiff.comp hM)
  convert h using 1
  funext t
  let p := rankOneTransverseOrbit r x ρ hρ t
  change p = (axial (rankOneSignatureMatrix r p), offDiagonal (rankOneSignatureMatrix r p))
  generalize p = q
  rcases q with ⟨a, z⟩
  rfl

theorem contDiffAt_rankOneTransversePolar (r : ℕ) (x ρ : ℝ) (hρ : 0 < ρ) :
    ContDiffAt ℝ ∞ (rankOneTransversePolar r x ρ hρ.ne') 0 := by
  let P := rankOneTransverseOrbit r x ρ hρ.ne'
  have hP := (contDiff_rankOneTransverseOrbit r x ρ hρ.ne').contDiffAt (x := (0 : T))
  have hre : ContDiffAt ℝ ∞ (fun t => (P t).2.re) 0 :=
    Complex.reCLM.contDiff.contDiffAt.comp 0 hP.snd
  have him : ContDiffAt ℝ ∞ (fun t => (P t).2.im) 0 :=
    Complex.imCLM.contDiff.contDiffAt.comp 0 hP.snd
  have h0 : 0 < (P 0).2.re := by simpa [P] using hρ
  have ha := (him.div hre h0.ne').arctan.congr_of_eventuallyEq
    (f₁ := fun t => (P t).2.arg) (by
      filter_upwards [hre.continuousAt.eventually (lt_mem_nhds h0)] with t ht
      exact arg_eq_arctan_of_re_pos ht)
  exact (LinearEquiv.finTwoArrow ℝ ℝ).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp
    0 (hP.fst.prodMk ha)

/-- The derivative and its absolute Jacobian for the transverse inverse orbit map. -/
def HarrisShelstadRankOneOrbitJacobianStatement : Prop :=
  ∀ (r : ℕ) (x ρ : ℝ) (hρ : 0 < ρ),
    HasFDerivAt (rankOneTransversePolar r x ρ hρ.ne') (rankOnePolarJacobian r ρ) 0 ∧
      |(rankOnePolarJacobian r ρ).det| = 4 * ρ

theorem harrisShelstadRankOneOrbitJacobian : HarrisShelstadRankOneOrbitJacobianStatement := by
  intro r x ρ hρ
  constructor
  · let M := transverseMat r x ρ hρ.ne'
    let B := transverseComm r x ρ
    let z : T → ℂ := fun t => offDiagonal (M t)
    let dz := offDiagonal.comp B
    have hM : HasFDerivAt M B 0 := hasFDerivAt_transverseMat r x ρ hρ.ne'
    have hz : HasFDerivAt z dz 0 := offDiagonal.hasFDerivAt.comp (0 : T) hM
    have hz0 : z 0 = (ρ : ℂ) := by
      simp [z, M, transverseMat_zero, offDiagonal, rankOneSignatureMatrix]
    have hre : HasFDerivAt (fun t => (z t).re) (Complex.reCLM.comp dz) 0 :=
      Complex.reCLM.hasFDerivAt.comp (0 : T) hz
    have him : HasFDerivAt (fun t => (z t).im) (Complex.imCLM.comp dz) 0 :=
      Complex.imCLM.hasFDerivAt.comp (0 : T) hz
    have hinv := (hasFDerivAt_inv (x := (z 0).re) (by simpa [hz0] using hρ.ne')).comp (0 : T) hre
    have hquot : HasFDerivAt (fun t => (z t).im / (z t).re)
        (ρ⁻¹ • Complex.imCLM.comp dz) 0 := by
      simp only [div_eq_mul_inv]
      refine (him.fun_mul hinv).congr_fderiv ?_
      ext t
      simp [Function.comp_apply, hz0]
    have harg := hquot.arctan.congr_of_eventuallyEq (f₁ := fun t => (z t).arg) (by
      have hnear : ∀ᶠ t : T in 𝓝 0, 0 < (z t).re :=
        hre.continuousAt.eventually (lt_mem_nhds (show 0 < (z 0).re by simpa [hz0] using hρ))
      filter_upwards [hnear] with t ht
      exact arg_eq_arctan_of_re_pos ht)
    have hax := axial.hasFDerivAt.comp (0 : T) hM
    rw [show rankOneTransversePolar r x ρ hρ.ne' = _ from funext (transversePolar_eq r x ρ hρ.ne')]
    apply hasFDerivAt_pi''
    intro i
    fin_cases i
    · refine hax.congr_fderiv ?_
      ext t
      change axial (transverseComm r x ρ t) = rankOnePolarJacobian r ρ t 0
      simp [transverseComm_entry, axial, rankOneSignatureMatrix, rankOnePolarJacobian,
        Matrix.toLin'_apply, Matrix.mulVec_diagonal]
    · refine harg.congr_fderiv ?_
      ext t
      change (1 / (1 + ((z 0).im / (z 0).re) ^ 2)) *
        (ρ⁻¹ * (offDiagonal (transverseComm r x ρ t)).im) = rankOnePolarJacobian r ρ t 1
      simp [transverseComm_entry, hz0, offDiagonal, rankOneSignatureMatrix,
        rankOnePolarJacobian, Matrix.toLin'_apply, Matrix.mulVec_diagonal, Complex.mul_im]
      field_simp
  · by_cases hr : r = 1 <;>
      simp [rankOnePolarJacobian, ContinuousLinearMap.det, LinearMap.det_toLin', Matrix.det_diagonal,
        Fin.prod_univ_two, rankOneSignatureSign, hr, abs_mul, abs_of_pos hρ] <;> ring

end Langlands.Shimura.KottwitzReal
