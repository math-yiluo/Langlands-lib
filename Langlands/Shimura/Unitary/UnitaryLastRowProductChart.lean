import Langlands.Geometry.Manifold.LinearLieGroup.Exponential
import Langlands.Shimura.Unitary.UnitaryLastRowFibration

/-!
# A product chart for compact unitary Haar density

Multiply the stabilizer exponential by the exponential of the horizontal
last-row directions. In matrix values its derivative at zero is the
last-row Lie algebra coordinate equivalence.
-/

open Matrix NormedSpace
open Langlands.LinearLieGroup
open scoped ContDiff Matrix.Norms.L2Operator

namespace Langlands.Shimura

noncomputable section

set_option autoImplicit false

local notation "M" k:max => Matrix (Fin k) (Fin k) ℂ
local notation "U" k:max => signatureUnitary k k
local notation "K" k:max => Matrix.unitaryGroup (Fin k) ℂ
local notation "V" k:max => skewCommutant (signatureAdjoint k k) (1 : M k)
local notation "W" k:max => skewAdjoint.submodule ℝ (M k)
local notation "Q" k:max => (Matrix (Fin 1) (Fin k) ℂ × ℝ)
local notation "P" k:max => (↥(W k) × Q k)
local notation "eK" k:max => definiteSignatureUnitaryEquiv k
local notation "expModel" k:max => isExpLieAlgebra_signatureUnitary k k
local notation "L" => unitaryLastRowLieCoordinates
local notation "E" k:max =>
  Matrix.reindexAlgEquiv ℝ ℂ (finSumFinEquiv : Fin k ⊕ Fin 1 ≃ Fin (k + 1))

/-- Multiply the upper-left block exponential by the horizontal last-row
exponential. -/
def unitaryLastRowProductChart (m : ℕ) (x : P m) : U (m + 1) :=
  (eK (m + 1)).symm (unitaryLastRowBlock m (unitarySkewExp m x.1)) *
    (expModel (m + 1)).expG (L (0, x.2))

@[simp]
theorem unitaryLastRowProductChart_zero (m : ℕ) : unitaryLastRowProductChart m 0 = 1 := by
  simp [unitaryLastRowProductChart, show ((0 : W m), (0 : Q m)) = 0 from rfl]

private def lastRowTopBlock (m : ℕ) : M m →L[ℝ] M (m + 1) :=
  ((E m).toLinearMap.comp
    (show M m →ₗ[ℝ] Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) ℂ from
      { toFun := fun a => fromBlocks a 0 0 (0 : M 1)
        map_add' := by
          intro a b
          rw [fromBlocks_add]
          simp
        map_smul' := by
          intro c a
          rw [fromBlocks_smul]
          simp })).toContinuousLinearMap

private def lastRowBottomIdentity (m : ℕ) : M (m + 1) :=
  (E m) (fromBlocks (0 : M m) 0 0 (1 : M 1))

private theorem lastRowBlock_matrix (m : ℕ) (a : K m) :
    (unitaryLastRowBlock m a).val = lastRowTopBlock m a.val + lastRowBottomIdentity m := by
  change (E m) (fromBlocks a.val 0 0 (1 : M 1)) =
    (E m) (fromBlocks a.val 0 0 (0 : M 1)) + (E m) (fromBlocks (0 : M m) 0 0 (1 : M 1))
  rw [← map_add, fromBlocks_add]
  simp

private theorem lastRowProductChart_matrix (m : ℕ) (x : P m) :
    (unitaryLastRowProductChart m x).val.val =
      (lastRowTopBlock m (exp x.1.val) + lastRowBottomIdentity m) *
        exp ((L (0, x.2) : V (m + 1)) : M (m + 1)) := by
  change (unitaryLastRowBlock m (unitarySkewExp m x.1)).val *
    exp ((L (0, x.2) : V (m + 1)) : M (m + 1)) = _
  rw [lastRowBlock_matrix, unitarySkewExp_val]

private def lastRowAmbientCoordinates (m : ℕ) : P m →L[ℝ] M (m + 1) :=
  (V (m + 1)).subtypeL.comp
    (unitaryLastRowLieCoordinates (m := m)).toContinuousLinearEquiv.toContinuousLinearMap

private def lastRowHorizontalMatrix (m : ℕ) : P m →L[ℝ] M (m + 1) :=
  (lastRowAmbientCoordinates m).comp
    ((ContinuousLinearMap.inr ℝ (W m) (Q m)).comp (ContinuousLinearMap.snd ℝ (W m) (Q m)))

private def lastRowVerticalMatrix (m : ℕ) : P m →L[ℝ] M m :=
  (W m).subtypeL.comp (ContinuousLinearMap.fst ℝ (W m) (Q m))

theorem contDiff_unitaryLastRowProductChart (m : ℕ) :
    ContDiff ℝ 1 (fun x : P m => (unitaryLastRowProductChart m x).val.val) := by
  simp only [lastRowProductChart_matrix]
  exact (((lastRowTopBlock m).contDiff.comp
    ((contDiff_exp (M m)).comp (lastRowVerticalMatrix m).contDiff)).add contDiff_const).mul
      ((contDiff_exp (M (m + 1))).comp (lastRowHorizontalMatrix m).contDiff)

private theorem hasFDerivAt_exp_linear_zero {X A : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (T : X →L[ℝ] A) :
    HasFDerivAt (exp ∘ T) T 0 := by
  have h : HasFDerivAt (exp : A → A) (1 : A →L[ℝ] A) (T 0) := by
    rw [map_zero]
    exact hasFDerivAt_exp_zero
  simpa only [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp] using
    h.comp 0 T.hasFDerivAt

theorem hasFDerivAt_unitaryLastRowProductChart_zero (m : ℕ) :
    HasFDerivAt (fun x : P m => (unitaryLastRowProductChart m x).val.val)
      ((V (m + 1)).subtypeL.comp
        (unitaryLastRowLieCoordinates (m := m)).toContinuousLinearEquiv.toContinuousLinearMap)
      0 := by
  let a := lastRowVerticalMatrix m
  let z := lastRowHorizontalMatrix m
  have hA := (((lastRowTopBlock m).hasFDerivAt.comp (0 : P m)
    (hasFDerivAt_exp_linear_zero a)).add_const (lastRowBottomIdentity m))
  have hZ := hasFDerivAt_exp_linear_zero z
  have ha0 : (lastRowTopBlock m ∘ exp ∘ a) 0 + lastRowBottomIdentity m = 1 := by
    simp only [Function.comp_apply, map_zero, exp_zero]
    change (lastRowTopBlock m) (1 : K m).val + lastRowBottomIdentity m = 1
    rw [← lastRowBlock_matrix m (1 : K m), map_one]
    rfl
  have hz0 : (exp ∘ z) 0 = 1 := by simp
  simp only [lastRowProductChart_matrix]
  have h := hA.fun_mul' hZ
  rw [ha0, hz0] at h
  refine h.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
  simp only [ContinuousLinearMap.comp_apply, _root_.add_apply, MulOpposite.op_one, one_smul]
  change lastRowAmbientCoordinates m (0, x.2) + lastRowTopBlock m x.1.val =
    lastRowAmbientCoordinates m x
  have hleft : lastRowTopBlock m x.1.val = lastRowAmbientCoordinates m (x.1, 0) := by
    change (E m) (fromBlocks x.1.val 0 0 (0 : M 1)) =
      ((L (x.1, (0 : Q m)) : V (m + 1)) : M (m + 1))
    rw [show (0 : Q m) = (0, 0) from rfl, unitaryLastRowLieCoordinates_apply]
    simp
    rfl
  rw [hleft, ← map_add]
  simp

theorem continuous_unitaryLastRowProductChart (m : ℕ) :
    Continuous (unitaryLastRowProductChart m) := by
  have hA : Continuous (unitarySkewExp m) :=
    (eK m).continuous.comp ((expModel m).continuous_expG.comp
      (Submodule.inclusion (signatureSkewCommutant_definite m).ge).toContinuousLinearMap.continuous)
  have hZ : Continuous (fun x : P m => L (0, x.2)) :=
    (unitaryLastRowLieCoordinates (m := m)).toContinuousLinearEquiv.continuous.comp
      (continuous_const.prodMk continuous_snd)
  exact (((eK (m + 1)).symm.continuous.comp (unitaryLastRowBlock m).continuous).comp
    (hA.comp continuous_fst)).mul ((expModel (m + 1)).continuous_expG.comp hZ)

end

end Langlands.Shimura
