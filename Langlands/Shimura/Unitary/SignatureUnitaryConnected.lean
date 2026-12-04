import Langlands.Shimura.Unitary.SimilitudeArchimedean
import Langlands.Group.FormSelfAdjointMean
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unitary
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # Paths in the signature unitary group -/

noncomputable section

open NormedSpace Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

set_option autoImplicit false

namespace Langlands.Shimura

variable {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) ℂ

attribute [local instance] IsStarNormal.instContinuousFunctionalCalculus

local instance : NormedAlgebra ℚ M := NormedAlgebra.restrictScalars ℚ ℂ M

private theorem exp_smul_mul_exp_smul (x : M) (s t : ℝ) :
    exp (s • x) * exp (t • x) = exp ((s + t) • x) := by
  rw [add_smul, NormedSpace.exp_add_of_commute (((Commute.refl x).smul_left s).smul_right t)]

private def matrixExpUnit (x : M) : Mˣ where
  val := exp x
  inv := exp (-x)
  val_inv := by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl x).neg_right, add_neg_cancel, exp_zero]
  inv_val := by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl x).neg_left, neg_add_cancel, exp_zero]

private theorem continuous_matrixExpUnit : Continuous (matrixExpUnit (n := n)) := by
  rw [Units.continuous_iff]
  exact ⟨exp_continuous, exp_continuous.comp continuous_neg⟩

private theorem matrixExpUnit_mem_signatureUnitary (r : ℕ) {x : M}
    (hx : signatureAdjoint n r x = -x) :
    matrixExpUnit x ∈ signatureUnitary n r := by
  apply ((signatureAdjoint n r).mem_unitary_iff _).mpr
  change exp x * signatureAdjoint n r (exp x) = 1
  rw [AlgebraInvolution.apply_exp, hx, ← NormedSpace.exp_add_of_commute (Commute.refl x).neg_right,
    add_neg_cancel, exp_zero]

private theorem signatureAdjoint_smul_of_skew (r : ℕ) (t : ℝ) {x : M}
    (hx : signatureAdjoint n r x = -x) :
    signatureAdjoint n r (t • x) = -(t • x) := by
  rw [AlgebraInvolution.apply_smul, hx, smul_neg]

private theorem exists_skew_log_commuting (k j : M) (hk : k ∈ unitary M)
    (hj : IsSelfAdjoint j) (hkj : Commute k j) :
    ∃ y : M, star y = -y ∧ exp y = k ∧ Commute y j := by
  let f : ℂ → ℂ := fun z => ↑(Complex.arg z) * Complex.I
  let : Finite (spectrum ℂ k) := k.finite_spectrum.to_subtype
  have hf : ContinuousOn f (spectrum ℂ k) :=
    continuousOn_iff_continuous_domRestrict.mpr continuous_of_discreteTopology
  let y : M := cfc f k
  refine ⟨y, ?_, ?_, hkj.cfc ?_ f⟩
  · change star (cfc f k) = -(cfc f k)
    rw [← cfc_star, ← cfc_neg f k]
    apply cfc_congr
    intro z _
    simp [f]
  · have hk' : IsStarNormal k := isStarNormal_of_mem_unitary hk
    have hy : IsStarNormal y := cfc_predicate f k
    calc
      exp y = cfc (exp : ℂ → ℂ) y := (CFC.exp_eq_normedSpace_exp hy).symm
      _ = cfc (fun z => exp (f z)) k := (cfc_comp' _ f k exp_continuous.continuousOn hf hk').symm
      _ = cfc id k := by
        apply cfc_congr
        intro z hz
        have hz' : ‖z‖ = 1 := spectrum.norm_eq_one_of_unitary hk hz
        simpa [f, ← Complex.exp_eq_exp_ℂ, hz'] using Complex.norm_mul_exp_arg_mul_I z
      _ = k := cfc_id ℂ k hk'
  · change star k * j = j * star k
    simpa only [star_mul, hj.star_eq] using (congrArg star hkj.eq).symm

/-- Every signature unitary matrix is joined to the identity by a continuous
curve of matrices preserving the same Hermitian form. -/
theorem exists_signatureUnitary_curve (r : ℕ) (g : signatureUnitary n r) :
    ∃ γ : ℝ → signatureUnitary n r, Continuous γ ∧ γ 0 = 1 ∧ γ 1 = g := by
  let J := signatureMatrix n r
  have hJ : J * J = 1 := signatureMatrix_sq n r
  have hJstar : star J = J := signatureMatrix_star n r
  let u : Mˣ := g.val
  have hu : (u : M) * (J * star (u : M) * J) = 1 :=
    ((signatureAdjoint n r).mem_unitary_iff u).mp g.property
  have huInv : J * star (u : M) * J = (u⁻¹ : Mˣ).val :=
    u.mul_right_inj.mp (hu.trans (Units.mul_inv u).symm)
  have huRight : (u : M) * J * star (u : M) = J := by
    apply (signatureUnit n r).mul_left_inj.mp
    change ((u : M) * J * star (u : M)) * J = J * J
    rw [hJ]
    simpa only [mul_assoc] using hu
  have huLeft : star (u : M) * J * (u : M) = J := by
    have h : (J * star (u : M) * J) * (u : M) = 1 :=
      huInv.symm ▸ Units.inv_mul u
    apply (signatureUnit n r).mul_right_inj.mp
    change J * (star (u : M) * J * (u : M)) = J * J
    rw [hJ]
    simpa only [mul_assoc] using h
  let p : Mˣ := star u * u
  let x : M := CFC.log (p : M)
  have hP : (p : M).PosDef := Langlands.Group.FormSelfAdjointMean.posDef_star_mul_self u
  have hxSelf : IsSelfAdjoint x := IsSelfAdjoint.log
  have hxExp : exp x = (p : M) := CFC.exp_log _ hP.isStrictlyPositive
  let y := J * x * J
  have hySelf : IsSelfAdjoint y := by
    change star (J * x * J) = J * x * J
    simp only [star_mul, hJstar, hxSelf.star_eq, mul_assoc]
  have hyExp : exp y = J * (p : M) * J := by
    change exp (J * x * J) = _
    calc
      _ = J * exp x * J := NormedSpace.exp_units_conj (signatureUnit n r) x
      _ = _ := by rw [hxExp]
  have hyMul : exp y * (p : M) = 1 := by
    rw [hyExp]
    calc
      _ = J * (star (u : M) * ((u : M) * J * star (u : M)) * (u : M)) := by
        simp only [p, Units.val_mul, Units.coe_star, mul_assoc]
      _ = 1 := by rw [huRight, huLeft, hJ]
  have hnegMul : exp (-x) * (p : M) = 1 := by
    rw [← hxExp, ← NormedSpace.exp_add_of_commute (Commute.refl x).neg_left, neg_add_cancel, exp_zero]
  have hxSkew : signatureAdjoint n r x = -x := by
    change J * star x * J = -x
    rw [hxSelf.star_eq]
    calc
      y = CFC.log (exp y) := (CFC.log_exp y hySelf).symm
      _ = CFC.log (exp (-x)) := congrArg CFC.log (p.mul_left_inj.mp (hyMul.trans hnegMul.symm))
      _ = -x := CFC.log_exp _ hxSelf.neg
  let b := matrixExpUnit ((-(1 / 2) : ℝ) • x)
  let k := u * b
  have hb : b ∈ signatureUnitary n r :=
    matrixExpUnit_mem_signatureUnitary r (signatureAdjoint_smul_of_skew r _ hxSkew)
  have hkSignature : k ∈ signatureUnitary n r :=
    (signatureUnitary n r).mul_mem g.property hb
  have hbSelf : star (b : M) = (b : M) := by
    change star (exp ((-(1 / 2) : ℝ) • x)) = _
    rw [star_exp, star_smul, star_trivial, hxSelf.star_eq] <;> rfl
  have hkStarMul : star (k : M) * (k : M) = 1 := by
    have h :
        star (k : M) * (k : M) = (b : M) * (p : M) * (b : M) := by
      simp only [k, p, Units.val_mul, Units.coe_star, star_mul, hbSelf, mul_assoc]
    rw [h, ← hxExp]
    change exp ((-(1 / 2) : ℝ) • x) * exp x * exp ((-(1 / 2) : ℝ) • x) = 1
    rw [show exp x = exp ((1 : ℝ) • x) by rw [one_smul],
      exp_smul_mul_exp_smul, exp_smul_mul_exp_smul]
    norm_num
  have hk : (k : M) ∈ unitary M :=
    k.isUnit.mem_unitary_iff_star_mul_self.mpr hkStarMul
  have hkInv : star (k : M) = (k⁻¹ : Mˣ).val :=
    k.mul_left_inj.mp (hkStarMul.trans (Units.inv_mul k).symm)
  have hkAdjInv : J * star (k : M) * J = (k⁻¹ : Mˣ).val := by
    apply k.mul_right_inj.mp
    exact (((signatureAdjoint n r).mem_unitary_iff k).mp hkSignature).trans
      (Units.mul_inv k).symm
  have hkComm : Commute (k : M) J := by
    have h := congrArg star (hkAdjInv.trans hkInv.symm)
    have h' : J * (k : M) * J = (k : M) := by
      simpa only [star_mul, star_star, hJstar, mul_assoc] using h
    change (k : M) * J = J * (k : M)
    simpa only [mul_assoc, hJ, mul_one] using (congrArg (· * J) h').symm
  obtain ⟨z, hzStar, hzExp, hzComm⟩ := exists_skew_log_commuting (k : M) J hk hJstar hkComm
  have hzSkew : signatureAdjoint n r z = -z := by
    change J * star z * J = -z
    rw [hzStar, mul_neg, neg_mul, ← hzComm.eq, mul_assoc, hJ, mul_one]
  let γ (t : ℝ) : signatureUnitary n r :=
    ⟨matrixExpUnit (t • z) * matrixExpUnit ((t / 2) • x), (signatureUnitary n r).mul_mem
      (matrixExpUnit_mem_signatureUnitary r (signatureAdjoint_smul_of_skew r t hzSkew))
      (matrixExpUnit_mem_signatureUnitary r (signatureAdjoint_smul_of_skew r (t / 2) hxSkew))⟩
  refine ⟨γ, ?_, ?_, ?_⟩
  · exact ((continuous_matrixExpUnit.comp (continuous_id.smul continuous_const)).mul
      (continuous_matrixExpUnit.comp ((continuous_id.div_const 2).smul continuous_const))).subtype_mk _
  · apply Subtype.ext
    apply Units.ext
    simp [γ, matrixExpUnit]
  · apply Subtype.ext
    apply Units.ext
    change exp ((1 : ℝ) • z) * exp ((1 / 2 : ℝ) • x) = (u : M)
    rw [one_smul, hzExp]
    change (u : M) * exp ((-(1 / 2) : ℝ) • x) * exp ((1 / 2 : ℝ) • x) = (u : M)
    rw [mul_assoc, exp_smul_mul_exp_smul, neg_add_cancel, zero_smul, exp_zero, mul_one]

end Langlands.Shimura
