import Langlands.Shimura.PEL.HarrisTaylorCMCoefficientMatrixFactor
import Langlands.Shimura.Coefficients.SplitChartBaseChange
import Langlands.Shimura.Coefficients.SplitChartTangentWeight

/-! # Comparison of split charts at the distinguished coefficient factor -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField AlgebraInvolution _root_.Algebra
open scoped TensorProduct Classical

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F] {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  {K : Type} [Field K] [NumberField K]
  {S : Type} [Field S] [Algebra ℂ S] [Algebra ℝ S] [IsScalarTower ℝ ℂ S]
  [Algebra ℚ S] [IsScalarTower ℚ ℝ S] [Algebra K S]

local notation "Places" => (E →+* ℝ)
local notation "place" => C.distinguished
local notation "Mat" T:max => Matrix (Fin n) (Fin n) T
local notation "Alg" T:max => (T ⊗[K] (K ⊗[ℚ] A))
local notation "Gcoeff" => AlgebraInvolution.baseChange D.rationalInvolution K

/-- The selected factor of a compatible split chart differs from the Harris distinguished
first matrix by an inner change of basis. -/
theorem exists_cmHarrisSupportedMatrix_conjugation {J : Type} [Fintype J] [DecidableEq J]
    (χ : SplitChart (Gcoeff) S J n) :
    ∃ (j : J) (P : (Mat S)ˣ), ∀ M : Mat S, χ.singleLinear j M =
      cmHarrisCoefficientSupportedMatrix (K := K) D C S ((P : Mat S) * M * (↑P⁻¹ : Mat S)) := by
  let e := cmHarrisCoefficientMatrixChart (K := K) D C S
  let ψ := χ.equiv.symm.trans e
  let pr := (AlgHom.fst S (Mat S) (Mat S)).comp (Pi.evalAlgHom S (fun _ : Places => Mat S × Mat S) place)
  let f := pr.comp ψ.toAlgHom
  have hf : Function.Surjective f := by
    intro Y
    refine ⟨ψ.symm (fun _ => (Y, 0)), ?_⟩
    change (ψ (ψ.symm (fun _ => (Y, 0))) place).1 = Y
    rw [AlgEquiv.apply_symm_apply]
  obtain ⟨j, P, hP⟩ := Langlands.Shimura.exists_factor_conjugation (Nat.zero_lt_of_lt C.rank_gt_one) f hf
  let U : Places → Mat S × Mat S := fun q => (if q = place then 0 else 1, 1)
  let u := e.symm U
  have hu : χ.equiv u j = 0 := by
    have H := hP (χ.equiv u)
    change (e (χ.equiv.symm (χ.equiv u)) place).1 =
      (P : Mat S) * χ.equiv u j * (↑P⁻¹ : Mat S) at H
    rw [AlgEquiv.symm_apply_apply, show e u = U from e.apply_symm_apply U] at H
    have H' := congrArg (fun M : Mat S => (↑P⁻¹ : Mat S) * M * (P : Mat S)) H
    have hzero : (U place).1 = 0 := by simp [U]
    rw [hzero, mul_zero, zero_mul] at H'
    have heq : (↑P⁻¹ : Mat S) * ((P : Mat S) * χ.equiv u j * (↑P⁻¹ : Mat S)) * (P : Mat S) =
        χ.equiv u j := by
      rw [← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, mul_assoc, Units.inv_mul, mul_one]
    rw [heq] at H'
    exact H'.symm
  refine ⟨j, P, fun M => ?_⟩
  let x := χ.singleLinear j M
  have hx : x * u = 0 := by
    apply χ.equiv.injective
    rw [_root_.map_mul, map_zero]
    change χ.equiv (χ.singleLinear j M) * χ.equiv u = 0
    rw [χ.equiv_singleLinear, ← Pi.single_mul_left, hu, mul_zero, Pi.single_zero]
  have he (q : Places) : e x q * U q = 0 := by
    have H := congrArg (fun y : Alg S => e y q) hx
    change e (x * u) q = e 0 q at H
    rw [_root_.map_mul, map_zero, Pi.mul_apply, Pi.zero_apply, show e u = U from e.apply_symm_apply U] at H
    exact H
  apply e.injective
  change e x = e (cmHarrisCoefficientSupportedMatrix (K := K) D C S _)
  rw [cmHarrisCoefficientMatrixChart_supported]
  funext q
  have hs : (e x q).2 = 0 := by
    have H := congrArg Prod.snd (he q)
    simpa only [U, Prod.snd_mul, mul_one, Prod.snd_zero] using H
  by_cases hq : q = place
  · subst q
    rw [Pi.single_eq_same]
    refine Prod.ext ?_ hs
    have H := hP (Pi.single j M)
    change (e (χ.equiv.symm (Pi.single j M)) place).1 =
      (P : Mat S) * (Pi.single j M : J → Mat S) j * (↑P⁻¹ : Mat S) at H
    rw [Pi.single_eq_same] at H
    exact H
  · rw [Pi.single_eq_of_ne hq]
    refine Prod.ext ?_ hs
    have H := congrArg Prod.fst (he q)
    simpa only [U, Prod.fst_mul, hq, ite_false, mul_one, Prod.fst_zero] using H

/-- Conjugation by the distinguished group factor acts on the distinguished tangent by
matrix conjugation. -/
theorem cmHarrisCoefficientTangent_conj (P : (Mat S)ˣ) (M : Mat S) :
    let g := cmHarrisCoefficientPointFactor (K := K) D C S P
    (g.val.1 : Alg S) * cmHarrisCoefficientTangent (K := K) D C S M * ((g.val.1⁻¹ : (Alg S)ˣ) : Alg S) =
      cmHarrisCoefficientTangent (K := K) D C S ((P : Mat S) * M * (↑P⁻¹ : Mat S)) := by
  intro g
  let e := cmHarrisCoefficientMatrixChart (K := K) D C S
  let τ := (Gcoeff).baseChange S
  let p := cmHarrisCoefficientSupportedMatrix (K := K) D C S
  have hfirst (U : (Mat S)ˣ) :
      (e ((cmHarrisCoefficientPointFactor (K := K) D C S U).val.1 : Alg S) place).1 = U.val := by
    change (cmHarrisCoefficientMatrixChart (K := K) D C S
      ((cmHarrisCoefficientPointFactor (K := K) D C S U).val.1 : Alg S) place).1 = U.val
    rw [← cmHarrisCoefficientGroupChart_matrix]
    change (((cmHarrisCoefficientGroupChart (K := K) D C S)
      ((cmHarrisCoefficientGroupChart (K := K) D C S).symm (cmHarrisProductFactor D C S U))).1 place : Mat S) = U.val
    rw [MulEquiv.apply_symm_apply]
    simp [cmHarrisProductFactor]
  have hp : (g.val.1 : Alg S) * p M * ((g.val.1⁻¹ : (Alg S)ˣ) : Alg S) =
      p ((P : Mat S) * M * (↑P⁻¹ : Mat S)) := by
    apply e.injective
    rw [_root_.map_mul, _root_.map_mul]
    change (cmHarrisCoefficientMatrixChart (K := K) D C S (g.val.1 : Alg S)) *
      (cmHarrisCoefficientMatrixChart (K := K) D C S (p M)) *
      (cmHarrisCoefficientMatrixChart (K := K) D C S ((g.val.1⁻¹ : (Alg S)ˣ) : Alg S)) =
      cmHarrisCoefficientMatrixChart (K := K) D C S (p _)
    rw [cmHarrisCoefficientMatrixChart_supported, cmHarrisCoefficientMatrixChart_supported]
    funext q
    by_cases hq : q = place
    · subst q
      rw [Pi.mul_apply, Pi.mul_apply, Pi.single_eq_same, Pi.single_eq_same]
      apply Prod.ext
      · have hi : (e ((g.val.1⁻¹ : (Alg S)ˣ) : Alg S) place).1 = (↑P⁻¹ : Mat S) := by
          change (e ((g⁻¹ : (Gcoeff).Points S).val.1 : Alg S) place).1 = _
          change (e ((((cmHarrisCoefficientPointFactor (K := K) D C S) P)⁻¹).val.1 : Alg S) place).1 = _
          rw [← _root_.map_inv]
          exact hfirst P⁻¹
        exact congrArg₂ (· * ·) (congrArg (· * M) (hfirst P)) hi
      · simp
    · simp [Pi.single_eq_of_ne hq, Pi.mul_apply]
  rw [cmHarrisCoefficientTangent_apply, cmHarrisCoefficientTangent_apply, mul_sub, sub_mul]
  change _ - (g.val.1 : Alg S) * τ (p M) * ((g.val.1⁻¹ : (Alg S)ˣ) : Alg S) = _
  rw [← apply_conj_of_mem_similitudes (τ := τ) g, hp]

section ScalarChange

variable [Algebra K ℂ] [IsScalarTower K ℂ S]

/-- The support inclusion for the Harris distinguished matrix commutes with complex scalar
extension. -/
theorem cmHarrisCoefficientSupportedMatrix_change (M : Mat ℂ) :
    changeCoefficients (IsScalarTower.toAlgHom K ℂ S) (cmHarrisCoefficientSupportedMatrix (K := K) D C ℂ M) =
      cmHarrisCoefficientSupportedMatrix (K := K) D C S (M.map (algebraMap ℂ S)) := by
  let f := IsScalarTower.toAlgHom K ℂ S
  let fC := Algebra.ofId ℂ S
  let eC := baseChangeTowerEquiv ℚ K ℂ A
  let eS := baseChangeTowerEquiv ℚ K S A
  let x := cmHarrisCoefficientSupportedMatrix (K := K) D C ℂ M
  let y := eC.symm x
  have hi : eS.symm (changeCoefficients f x) = changeCoefficients ((fC.restrictScalars ℝ).restrictScalars ℚ) y := by
    apply eS.injective
    rw [AlgEquiv.apply_symm_apply]
    exact ((baseChangeTowerEquiv_naturality f y).trans
      (congrArg (changeCoefficients f) (eC.apply_symm_apply x))).symm
  apply (cmHarrisCoefficientMatrixChart (K := K) D C S).injective
  change C.scalarMatrixEquiv D.totallyRealBasis S (eS.symm (changeCoefficients f x)) = _
  rw [hi, C.scalarMatrixEquiv_natural D.totallyRealBasis fC, cmHarrisCoefficientMatrixChart_supported]
  change (fun q => ((cmHarrisCoefficientMatrixChart (K := K) D C ℂ x q).1.map fC,
      (cmHarrisCoefficientMatrixChart (K := K) D C ℂ x q).2.map fC)) = _
  rw [cmHarrisCoefficientMatrixChart_supported]
  funext q
  by_cases hq : q = place <;> simp [hq] <;> rfl

/-- The anti-invariant distinguished tangent commutes with complex scalar extension. -/
theorem cmHarrisCoefficientTangent_change (M : Mat ℂ) :
    changeCoefficients (IsScalarTower.toAlgHom K ℂ S) (cmHarrisCoefficientTangent (K := K) D C ℂ M) =
      cmHarrisCoefficientTangent (K := K) D C S (M.map (algebraMap ℂ S)) := by
  rw [cmHarrisCoefficientTangent_apply, cmHarrisCoefficientTangent_apply, map_sub,
    (Gcoeff).changeCoefficients_involution, cmHarrisCoefficientSupportedMatrix_change]

end ScalarChange

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
