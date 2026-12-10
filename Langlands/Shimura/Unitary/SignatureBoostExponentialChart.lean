import Langlands.Shimura.Unitary.SignatureBoostLieCoordinates
import Langlands.Shimura.Unitary.SignatureUnitaryExponential

/-!
# A boost chart with compact exponentials

The rectangular boost and the two compact exponentials have the assembled
Lie algebra coordinate map as their derivative at the identity.
-/

open Matrix NormedSpace Langlands.LinearLieGroup
open scoped ContDiff Matrix.Norms.L2Operator

namespace Langlands.Shimura

noncomputable section

set_option autoImplicit false

variable {n r : ℕ}

local notation "p" => min n r
local notation "q" => n - min n r
local notation "Cross" => Matrix (Fin p) (Fin q) ℂ
local notation "Pos" => Matrix (Fin p) (Fin p) ℂ
local notation "Neg" => Matrix (Fin q) (Fin q) ℂ
local notation "Full" => Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ
local notation "Std" => Matrix (Fin n) (Fin n) ℂ
local notation "K₊" => skewAdjoint.submodule ℝ Pos
local notation "K₋" => skewAdjoint.submodule ℝ Neg
local notation "P" => Cross × (K₊ × K₋)
local notation "L" => skewCommutant (signatureAdjoint n r) (1 : Std)
local notation "E" => Matrix.reindexAlgEquiv ℂ ℂ (signatureSplitFinEquiv n r)

private local instance : FiniteDimensional ℝ P :=
  FiniteDimensional.of_injective (signatureBoostLieCoordinates (n := n) (r := r)).toLinearMap
    (signatureBoostLieCoordinates (n := n) (r := r)).injective

/-- Multiply the rectangular boost by the block diagonal compact exponential. -/
def signatureBoostExponentialChart (x : P) : signatureUnitary n r :=
  signatureBoostStandardTrivialization
    (x.1, (unitarySkewExp p x.2.1, unitarySkewExp q x.2.2))

theorem signatureBoostExponentialChart_matrix (x : P) :
    (signatureBoostExponentialChart x).val.val =
      E (signatureBoostMatrix x.1 *
        fromBlocks (exp (x.2.1 : Pos)) 0 0 (exp (x.2.2 : Neg))) := by
  simp only [signatureBoostExponentialChart, signatureBoostStandardTrivialization_matrix,
    unitarySkewExp_val]

@[simp]
theorem signatureBoostExponentialChart_zero :
    signatureBoostExponentialChart (0 : P) = 1 := by
  apply Subtype.ext
  apply Units.ext
  rw [signatureBoostExponentialChart_matrix]
  change E (signatureBoostMatrix 0 * fromBlocks (exp (0 : Pos)) 0 0 (exp (0 : Neg))) = 1
  rw [signatureBoostMatrix_zero, exp_zero, exp_zero, fromBlocks_one, one_mul, map_one]

private theorem hasFDerivAt_exp_linear_zero {X A : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] (T : X →L[ℝ] A) :
    HasFDerivAt (exp ∘ T) T 0 := by
  have h : HasFDerivAt (exp : A → A) (1 : A →L[ℝ] A) (T 0) := by
    rw [map_zero]
    exact hasFDerivAt_exp_zero
  simpa only [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp] using
    h.comp 0 T.hasFDerivAt

/-- The chart's matrix map is continuously differentiable. -/
theorem contDiff_signatureBoostExponentialChart :
    ContDiff ℝ 1 (fun x : P => (signatureBoostExponentialChart x).val.val) := by
  let reindex : Full →L[ℝ] Std :=
    ((E).toLinearEquiv.restrictScalars ℝ).toLinearMap.toContinuousLinearMap
  let block : Pos × Neg →L[ℝ] Full :=
    signatureBoostBlockTangent.comp (ContinuousLinearMap.inr ℝ Cross (Pos × Neg))
  have hB : ContDiff ℝ 1 (fun x : P => signatureBoostMatrix x.1) :=
    (contDiff_signatureBoostMatrix.of_le (by simp)).comp contDiff_fst
  have hA : ContDiff ℝ 1 (fun x : P => exp (x.2.1 : Pos)) :=
    (contDiff_exp Pos).comp ((K₊).subtypeL.contDiff.comp (contDiff_fst.comp contDiff_snd))
  have hD : ContDiff ℝ 1 (fun x : P => exp (x.2.2 : Neg)) :=
    (contDiff_exp Neg).comp ((K₋).subtypeL.contDiff.comp (contDiff_snd.comp contDiff_snd))
  simp only [signatureBoostExponentialChart_matrix]
  convert reindex.contDiff.comp (hB.mul (block.contDiff.comp (hA.prodMk hD))) using 1
  funext x
  simp [reindex, block, Function.comp_apply]

/-- Its derivative in matrix values is the inclusion of the assembled Lie
algebra coordinates. -/
theorem hasFDerivAt_signatureBoostExponentialChart_zero :
    HasFDerivAt (fun x : P => (signatureBoostExponentialChart x).val.val)
      ((L).subtypeL.comp
        (signatureBoostLieCoordinates (n := n) (r := r)).toContinuousLinearEquiv.toContinuousLinearMap)
      0 := by
  let reindex : Full →L[ℝ] Std :=
    ((E).toLinearEquiv.restrictScalars ℝ).toLinearMap.toContinuousLinearMap
  let b : P →L[ℝ] Cross := ContinuousLinearMap.fst ℝ Cross (K₊ × K₋)
  let a : P →L[ℝ] Pos := (K₊).subtypeL.comp
    ((ContinuousLinearMap.fst ℝ K₊ K₋).comp (ContinuousLinearMap.snd ℝ Cross (K₊ × K₋)))
  let d : P →L[ℝ] Neg := (K₋).subtypeL.comp
    ((ContinuousLinearMap.snd ℝ K₊ K₋).comp (ContinuousLinearMap.snd ℝ Cross (K₊ × K₋)))
  let block : Pos × Neg →L[ℝ] Full :=
    signatureBoostBlockTangent.comp (ContinuousLinearMap.inr ℝ Cross (Pos × Neg))
  have hB : HasFDerivAt (signatureBoostMatrix ∘ b) (signatureBoostTangent.comp b) 0 :=
    ((map_zero b).symm ▸ hasFDerivAt_signatureBoostMatrix_zero).comp 0 b.hasFDerivAt
  have hK := block.hasFDerivAt.comp (0 : P)
    ((hasFDerivAt_exp_linear_zero a).prodMk (hasFDerivAt_exp_linear_zero d))
  have hB0 : (signatureBoostMatrix ∘ b) 0 = (1 : Full) := by
    simp only [Function.comp_apply, map_zero, signatureBoostMatrix_zero]
  have hK0 : ((block : Pos × Neg → Full) ∘ fun x => ((exp ∘ a) x, (exp ∘ d) x)) 0 = 1 := by
    simp [block, fromBlocks_one]
  have h := reindex.hasFDerivAt.comp (0 : P) (hB.fun_mul' hK)
  rw [hB0, hK0] at h
  have hfun : (fun x : P => (signatureBoostExponentialChart x).val.val) =
      reindex ∘ fun x => (signatureBoostMatrix ∘ b) x * block ((exp ∘ a) x, (exp ∘ d) x) := by
    funext x
    simp [signatureBoostExponentialChart_matrix, reindex, block, b, a, d, Function.comp_apply]
  rw [hfun]
  refine h.congr_fderiv (ContinuousLinearMap.ext fun ⟨B, A, D⟩ => ?_)
  simp only [ContinuousLinearMap.comp_apply, _root_.add_apply,
    MulOpposite.op_one, one_smul]
  change E (block (A.val, D.val) + signatureBoostTangent B) =
    (signatureBoostLieCoordinates (n := n) (r := r) (B, (A, D)) : Std)
  simp only [signatureBoostLieCoordinates_apply, signatureBoostTangent_apply, block,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    signatureBoostBlockTangent_apply, conjTranspose_zero, fromBlocks_add,
    zero_add, add_zero]

end

end Langlands.Shimura
