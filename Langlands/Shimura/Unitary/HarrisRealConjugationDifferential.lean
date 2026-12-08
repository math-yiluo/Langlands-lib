import Langlands.Shimura.Unitary.HarrisCayleyTranslationJacobian
import Langlands.Shimura.Unitary.HarrisWeylDeterminant

/-! # The real differential of conjugation in Harris Cayley coordinates -/

noncomputable section

open NormedSpace
open Langlands.BaseChange Langlands.JacquetLanglands Langlands.LinearLieGroup
open scoped BigOperators Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Shimura

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "G" => HarrisUnitaryGroup n I d
local notation "S" => HarrisUnitaryLieModel n I d
local notation "F" => EuclideanSpace ℝ (Fin (Module.finrank ℝ S))
local notation "v" => harrisUnitaryMatrix (n := n) (I := I) (d := d)
local notation "e" => harrisLieCoord n I d
local notation "expG" => harrisUnitaryExp n I d

private theorem hasFDerivAt_cayleyInverse_one {R : Type*}
    [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] :
    HasFDerivAt cayleyInverse ((1 / 2 : ℝ) • (1 : R →L[ℝ] R)) (1 : R) := by
  have h := (analyticAt_cayleyInverse (isUnit_one_add_one (R := R))).differentiableAt.hasFDerivAt
  refine h.congr_fderiv (ContinuousLinearMap.ext fun X => ?_)
  have hExp : HasDerivAt (fun t : ℝ => exp (t • X)) X 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
  have hComp := h.comp_hasDerivAt_of_eq (0 : ℝ) hExp (by simp)
  have hHalf : HasDerivAt (fun t : ℝ => cayleyInverse (exp (t • X))) ((1 / 2 : ℝ) • X) 0 := by
    simpa [cayleyTransform] using
      hasDerivAt_cayleyInverse_mul_exp (Y := (0 : R)) (by simp) X
  exact hComp.unique hHalf

private theorem hasFDerivAt_exp_linear (U : F →L[ℝ] S) :
    HasFDerivAt (fun x => exp (U x : M)) ((S).subtypeL.comp U) 0 := by
  let A := (S).subtypeL.comp U
  have h : HasFDerivAt exp (1 : M →L[ℝ] M) (A 0) := by
    rw [map_zero]
    exact hasFDerivAt_exp_zero
  exact (h.comp (0 : F) A.hasFDerivAt).congr_fderiv
    (ContinuousLinearMap.ext fun _ => rfl)

omit [Fintype I] in
private theorem coe_mul_inv (g : G) : v g * v g⁻¹ = 1 := by
  change (↑(g.val * (g.val)⁻¹) : M) = 1
  rw [mul_inv_cancel]
  rfl

/-- Right translation by the inverse of `q t q⁻¹` centers the conjugation
map at the identity. The two linear maps specify its transverse and Cartan
directions. -/
def harrisCenteredConjugation (q t : G) (U V : F →L[ℝ] S) (x : F) : G :=
  q * (expG (U x) * expG (V x) * t * expG (-U x) * t⁻¹) * q⁻¹

private theorem harrisCenteredConjugation_zero (q t : G) (U V : F →L[ℝ] S) :
    harrisCenteredConjugation q t U V 0 = 1 := by
  simp [harrisCenteredConjugation, harrisUnitaryExp_zero]

private theorem hasFDerivAt_harrisCenteredConjugation (q t : G) (U V : F →L[ℝ] S) :
    HasFDerivAt (fun x => v (harrisCenteredConjugation q t U V x))
      ((S).subtypeL.comp ((harrisUnitaryLieModelAd q).toContinuousLinearMap.comp
        (U + V - (harrisUnitaryLieModelAd t).toContinuousLinearMap.comp U))) 0 := by
  have hU := hasFDerivAt_exp_linear U
  have hV := hasFDerivAt_exp_linear V
  have hNeg := hasFDerivAt_exp_linear (-U)
  have hInner := (((hU.mul' hV).mul_const' (v t)).mul' hNeg).mul_const' (v t⁻¹)
  have h := (hInner.const_mul (v q)).mul_const' (v q⁻¹)
  refine (h.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => ?_)
  · change v q * (((exp (U 0 : M) * exp (V 0 : M) * v t * ((-U) x : M)) +
          (exp (U 0 : M) * (V x : M) + (U x : M) * exp (V 0 : M)) * v t *
            exp ((-U) 0 : M)) * v t⁻¹) * v q⁻¹ =
        (↑(harrisUnitaryLieModelAd q (U x + V x - harrisUnitaryLieModelAd t (U x))) : M)
    simp only [map_zero, Submodule.coe_zero, exp_zero, one_mul, mul_one, neg_apply]
    rw [coe_harrisUnitaryLieModelAd, Submodule.coe_sub, Submodule.coe_add,
      coe_harrisUnitaryLieModelAd, Submodule.coe_neg]
    rw [add_mul, mul_assoc (↑(V x) + ↑(U x) : M) (v t) (v t⁻¹),
      coe_mul_inv t, mul_one]
    noncomm_ring
  · simp only [Pi.mul_apply, neg_apply]
    change (v q * (exp (U x : M) * exp (V x : M) * v t * exp ((-U x : S) : M) * v t⁻¹) *
      v q⁻¹) = v (q * (expG (U x) * expG (V x) * t * expG (-U x) * t⁻¹) * q⁻¹)
    rw [← harrisUnitaryMatrix_exp, ← harrisUnitaryMatrix_exp, ← harrisUnitaryMatrix_exp]
    rfl

private theorem harrisCayleyCoordinateFrame_zero :
    harrisCayleyCoordinateFrame (0 : F) = (1 / 2 : ℝ) • (1 : F →L[ℝ] F) := by
  apply ContinuousLinearMap.ext
  intro x
  change harrisCayleyFrame n I d ((e).symm x) 0 = (1 / 2 : ℝ) • x
  rw [harrisCayleyFrame_apply]
  simp only [harrisCayleyParam, map_zero, Submodule.coe_zero, add_zero, sub_zero, one_mul, mul_one,
    map_smul, subspaceProj_coe, ContinuousLinearEquiv.apply_symm_apply]

/-- In the translated Cayley chart the conjugation differential has the
identity in the centralizer direction and minus the adjoint defect in the
transverse direction, followed by conjugation by `q` and the Cayley frame. -/
def HarrisRealConjugationDifferentialStatement : Prop :=
  ∀ (q t : G) (ht : ∀ τ, IsRegularSemisimple (harrisUnitaryComponentUnit t τ)),
    let D := harrisUnitaryAdjointDefect t
    let P := D.ker.projection D.range (isCompl_ker_range_harrisUnitaryAdjointDefect t ht)
    let V := P.toContinuousLinearMap.comp (e).symm.toContinuousLinearMap
    let U := (e).symm.toContinuousLinearMap - V
    let A := (e).toContinuousLinearMap.comp
      (((harrisUnitaryLieModelAd q).comp (P - D)).toContinuousLinearMap.comp
        (e).symm.toContinuousLinearMap)
    HasFDerivAt (fun x => harrisCayleyCoord n I d (harrisCenteredConjugation q t U V x))
      ((harrisCayleyCoordinateFrame (0 : F)).comp A) 0

theorem harrisRealConjugationDifferential :
    HarrisRealConjugationDifferentialStatement (n := n) (I := I) (d := d) := by
  intro q t ht
  let D := harrisUnitaryAdjointDefect t
  let h := isCompl_ker_range_harrisUnitaryAdjointDefect t ht
  let P := D.ker.projection D.range h
  let V := P.toContinuousLinearMap.comp (e).symm.toContinuousLinearMap
  let U := (e).symm.toContinuousLinearMap - V
  let A := (e).toContinuousLinearMap.comp
    (((harrisUnitaryLieModelAd q).comp (P - D)).toContinuousLinearMap.comp
      (e).symm.toContinuousLinearMap)
  let p := (e : S →L[ℝ] F).comp (subspaceProj S)
  change HasFDerivAt (fun x => p (cayleyInverse (v (harrisCenteredConjugation q t U V x))))
    ((harrisCayleyCoordinateFrame (0 : F)).comp A) 0
  have h1 := hasFDerivAt_harrisCenteredConjugation q t U V
  have h2 : HasFDerivAt cayleyInverse ((1 / 2 : ℝ) • (1 : M →L[ℝ] M))
      (v (harrisCenteredConjugation q t U V 0)) := by
    rw [harrisCenteredConjugation_zero]
    exact hasFDerivAt_cayleyInverse_one
  have h3 := h2.comp (0 : F) h1
  refine (p.hasFDerivAt.comp (0 : F) h3).congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
  have hz : D (P ((e).symm x)) = 0 := LinearMap.mem_ker.mp (Submodule.projection_apply_mem h _)
  have hz' : harrisUnitaryLieModelAd t (P ((e).symm x)) = P ((e).symm x) := sub_eq_zero.mp hz
  have hUV : U x + V x - harrisUnitaryLieModelAd t (U x) = (P - D) ((e).symm x) := by
    change (e).symm x - P ((e).symm x) + P ((e).symm x) -
      harrisUnitaryLieModelAd t ((e).symm x - P ((e).symm x)) =
      P ((e).symm x) - (harrisUnitaryLieModelAd t ((e).symm x) - (e).symm x)
    rw [sub_add_cancel, map_sub, hz']
    abel
  change p ((1 / 2 : ℝ) • (↑(harrisUnitaryLieModelAd q
    (U x + V x - harrisUnitaryLieModelAd t (U x))) : M)) =
    harrisCayleyCoordinateFrame (0 : F) (A x)
  rw [hUV, ← Submodule.coe_smul, harrisCayleyCoordinateFrame_zero]
  let Z := harrisUnitaryLieModelAd q ((P - D) ((e).symm x))
  change e (subspaceProj S (↑((1 / 2 : ℝ) • Z) : M)) = (1 / 2 : ℝ) • e Z
  rw [subspaceProj_coe, map_smul]

/-- The Haar density times the absolute conjugation Jacobian at the center
of the chart is the product of the absolute Weyl discriminants. -/
def HarrisRealConjugationJacobianStatement : Prop :=
  ∀ (q t : G) (ht : ∀ τ, IsRegularSemisimple (harrisUnitaryComponentUnit t τ)),
    let D := harrisUnitaryAdjointDefect t
    let P := D.ker.projection D.range (isCompl_ker_range_harrisUnitaryAdjointDefect t ht)
    let V := P.toContinuousLinearMap.comp (e).symm.toContinuousLinearMap
    let U := (e).symm.toContinuousLinearMap - V
    let f := fun x => harrisCayleyCoord n I d (harrisCenteredConjugation q t U V x)
    harrisCayleyHaarDensity (0 : F) * |(fderiv ℝ f 0).det| =
      ∏ τ, ‖weylDiscriminant (harrisUnitaryComponentUnit t τ)‖

theorem harrisRealConjugationJacobian :
    HarrisRealConjugationJacobianStatement (n := n) (I := I) (d := d) := by
  intro q t ht
  let D := harrisUnitaryAdjointDefect t
  let h := isCompl_ker_range_harrisUnitaryAdjointDefect t ht
  let P := D.ker.projection D.range h
  let T := (harrisUnitaryLieModelAd q).comp (P - D)
  let A := (e).toContinuousLinearMap.comp
    (T.toContinuousLinearMap.comp (e).symm.toContinuousLinearMap)
  let V := P.toContinuousLinearMap.comp (e).symm.toContinuousLinearMap
  let U := (e).symm.toContinuousLinearMap - V
  let f := fun x => harrisCayleyCoord n I d (harrisCenteredConjugation q t U V x)
  change harrisCayleyHaarDensity (0 : F) * |(fderiv ℝ f 0).det| = _
  have hd : fderiv ℝ f 0 = (harrisCayleyCoordinateFrame (0 : F)).comp A :=
    (harrisRealConjugationDifferential q t ht).fderiv
  rw [hd]
  change |(harrisCayleyCoordinateFrame (0 : F)).det|⁻¹ *
    |((harrisCayleyCoordinateFrame (0 : F)).comp A).det| = _
  have hf : (harrisCayleyCoordinateFrame (0 : F)).det ≠ 0 :=
    harrisCayleyCoordinateFrame_det_ne_zero (show IsUnit (1 - harrisCayleyParam n I d 0) by
      simp [harrisCayleyParam])
  have hdet : ((harrisCayleyCoordinateFrame (0 : F)).comp A).det =
      (harrisCayleyCoordinateFrame (0 : F)).det * T.det := by
    change LinearMap.det ((harrisCayleyCoordinateFrame (0 : F)).toLinearMap.comp A.toLinearMap) = _
    rw [LinearMap.det_comp]
    congr 1
    exact LinearMap.det_conj T (e).toLinearEquiv
  rw [hdet, abs_mul, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hf), one_mul]
  have hT : T.det = (P - D).det := by
    unfold T
    rw [LinearMap.det_comp, harrisUnitaryLieModelAd_det, one_mul]
  rw [hT, ← Real.norm_eq_abs, ← Complex.norm_real]
  have hw : (((P - D).det : ℝ) : ℂ) = ∏ τ, weylDiscriminant (harrisUnitaryComponentUnit t τ) :=
    harrisWeylDeterminant t ht
  rw [hw, norm_prod]

end Langlands.Shimura
