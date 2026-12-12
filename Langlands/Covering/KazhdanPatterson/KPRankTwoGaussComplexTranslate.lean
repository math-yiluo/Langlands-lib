import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussComplexJacquet
import Langlands.Covering.KazhdanPatterson.KPComplexFlatFamily
import Langlands.Covering.KazhdanPatterson.KPRankOneCell
import Langlands.Representation.GodementJacquet.ComplexMatrixHaar

/-!
# The torus translate in the complex rank-two Jacquet integral

In the single upper-root coordinate, a right translate by `diag(a, 1)` changes
the phase from `ψ(x)` to `ψ(a * x)`. It contributes the norm of `a` over `ℂ`
and the normalized inducing weight at `diag(1, a)`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Archimedean
open GeneralLinear (InversionRoot permutation transvectionUnit upperUnipotent)
open GeneralLinear.Iwasawa (diagonalUnits)
open Langlands.GodementJacquet (coe_complexAbsHom map_complex_mul_addHaar)

local notation "Root" => InversionRoot (Fin.revPerm : Equiv.Perm (Fin 2))
local notation "P" => (Fin 2 → ℂ)
local notation "G" => Langlands.GeneralLinear 2 ℂ
local notation "w₀" => permutation 2 ℂ Fin.revPerm
local notation "u" => transvectionUnit (0 : Fin 2) 1 (by decide)

private instance : Unique Root where
  default := ⟨(0, 1), by decide⟩
  uniq p := by
    rcases p with ⟨⟨i, j⟩, h⟩
    have hij := (KPComplexOpenCell.isInversionRoot_revPerm i j).mp h
    fin_cases i <;> fin_cases j <;> first | rfl | simp at hij

private def rootCoordinates : ℂ ≃L[ℂ] (Root → ℂ) :=
  (ContinuousLinearEquiv.funUnique Root ℂ ℂ).symm

private theorem jacquetPoint_rootCoordinates (x : ℂ) :
    KPComplexOpenCell.jacquetPoint (rootCoordinates x) = w₀ * u x := by
  apply Units.ext
  ext i j
  rw [KPComplexOpenCell.jacquetPoint_entry, GeneralLinear.permutation_mul_entry]
  change KPComplexOpenCell.unipotentEntry (rootCoordinates x) (Fin.rev i) j =
    Matrix.transvection (0 : Fin 2) 1 x (Fin.rev i) j
  have h01 : (0 : Fin 2) < 1 := by decide
  have h10 : ¬ (1 : Fin 2) < 0 := by decide
  fin_cases i <;> fin_cases j <;>
    simp [Fin.rev, KPComplexOpenCell.unipotentEntry, rootCoordinates, h01, h10,
      Matrix.transvection, Matrix.single, Matrix.of_apply]

/-- The complex rank-two Jacquet integral in the scalar upper-root coordinate. -/
def kpRankTwoGaussComplexJacquetIntegral (μ : Measure ℂ) (ψ : ℂ → ℂ)
    (F : G → ℂ) : ℂ :=
  ∫ x, ψ x * F (w₀ * u x) ∂μ

/-- For a continuous phase nonzero at zero, a smooth flat family gives Jacquet integrals
that converge for all parameters, are entire, and are nonzero at `s₀`. -/
theorem exists_kpRankTwoGaussComplexJacquetIntegral_ne_zero
    (μ : Measure ℂ) [μ.IsAddHaarMeasure] {ψ : ℂ → ℂ} (hψ : Continuous ψ) (hψ₀ : ψ 0 ≠ 0)
    (k : Fin 2 → ℤ) (s₀ : P) :
    ∃ F : P → G → ℂ, IsKPComplexFlatFamily k F ∧ (∀ s, F s ≠ 0) ∧
      (∀ s, Integrable (fun x => ψ x * F s (w₀ * u x)) μ) ∧
      Differentiable ℂ (fun s => kpRankTwoGaussComplexJacquetIntegral μ ψ (F s)) ∧
      kpRankTwoGaussComplexJacquetIntegral μ ψ (F s₀) ≠ 0 := by
  let e := rootCoordinates
  let η := ψ ∘ e.symm
  have hη : Continuous η := hψ.comp e.symm.continuous
  have hη₀ : η 0 ≠ 0 := by simpa [η] using hψ₀
  let hμ : (μ.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  obtain ⟨F, hF, hint, hd, hne⟩ :=
    KPComplexOpenCell.exists_phaseJacquetIntegral_ne_zero (μ.map e) hη hη₀ k s₀
  have hemb : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hend (s : P) :
      KPComplexOpenCell.phaseJacquetIntegrand η (F s) ∘ e =
        fun x => ψ x * F s (w₀ * u x) := by
    funext x
    simp only [Function.comp_apply, KPComplexOpenCell.phaseJacquetIntegrand, η,
      e.symm_apply_apply, e, jacquetPoint_rootCoordinates]
  have hI : (fun s => KPComplexOpenCell.phaseJacquetIntegral (μ.map e) η (F s)) =
      fun s => kpRankTwoGaussComplexJacquetIntegral μ ψ (F s) := by
    funext s
    rw [KPComplexOpenCell.phaseJacquetIntegral, hemb.integral_map]
    exact congrArg (fun f : ℂ → ℂ => ∫ x, f x ∂μ) (hend s)
  have hFne (s : P) : F s ≠ 0 := by
    intro hs
    have hz : IsKPComplexFlatFamily k (0 : P → G → ℂ) := (kpComplexFlatFamilies k).zero_mem
    have hzero := hF.eq_of_apply_eq hz hs
    apply hne
    simp [hzero, KPComplexOpenCell.phaseJacquetIntegral, KPComplexOpenCell.phaseJacquetIntegrand]
  rw [hI] at hd
  refine ⟨F, hF, hFne, fun s => ?_, hd, congrFun hI s₀ ▸ hne⟩
  rw [← hend]
  exact hemb.integrable_map_iff.mp (hint s)

private theorem upper_root_mul_diagonal (a : ℂˣ) (y : ℂ) :
    u ((a : ℂ) * y) * diagonalUnits (![a, 1] : Fin 2 → ℂˣ) =
      diagonalUnits (![a, 1] : Fin 2 → ℂˣ) * u y := by
  have h := diagonalUnits_mul_transvectionUnit_mul_inv (![a, 1] : Fin 2 → ℂˣ)
    (by decide : (0 : Fin 2) ≠ 1) y
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, div_one] at h
  exact (mul_inv_eq_iff_eq_mul.mp h).symm

private theorem w₀_mul_diagonal (a : ℂˣ) :
    w₀ * diagonalUnits (![a, 1] : Fin 2 → ℂˣ) =
      diagonalUnits (![1, a] : Fin 2 → ℂˣ) * w₀ := by
  have h : (fun i => (![a, 1] : Fin 2 → ℂˣ) (Fin.revPerm⁻¹ i)) = ![1, a] := by
    funext i
    fin_cases i <;> rfl
  rw [GeneralLinear.permutation_mul_diagonalUnits, h]

private theorem integral_mul_inv (μ : Measure ℂ) [μ.IsAddHaarMeasure]
    (a : ℂˣ) (f : ℂ → ℂ) :
    (∫ x, f (((a⁻¹ : ℂˣ) : ℂ) * x) ∂μ) =
      ((‖(a : ℂ)‖ ^ 2 : ℝ) : ℂ) * ∫ y, f y ∂μ := by
  let e : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.smulLeft a⁻¹
  have hchange : (∫ x, f x ∂μ.map (fun x => ((a⁻¹ : ℂˣ) : ℂ) * x)) =
      ∫ x, f (((a⁻¹ : ℂˣ) : ℂ) * x) ∂μ :=
    e.toHomeomorph.toMeasurableEquiv.measurableEmbedding.integral_map f
  rw [← hchange, map_complex_mul_addHaar μ a⁻¹.ne_zero, Units.val_inv_eq_inv_val,
    map_inv₀, inv_inv, integral_smul_nnreal_measure, NNReal.smul_def,
    coe_complexAbsHom, Complex.real_smul]

/-- Move the two diagonal weights out of the Jacquet integral and change variables
from `x` to `a⁻¹ * x`. The square of the complex norm is the Haar Jacobian. -/
theorem kpRankTwoGaussComplexJacquetIntegral_translate (μ : Measure ℂ) [μ.IsAddHaarMeasure]
    (ψ : ℂ → ℂ) {χ : ℕ → ℂˣ → ℂ} {F : G → ℂ} (hF : F ∈ principalSeries ℂ 2 χ)
    (d : Fin 2 → ℂˣ) (a : ℂˣ) :
    (∫ x, ψ x * F (diagonalUnits d * w₀ * u x * diagonalUnits (![a, 1] : Fin 2 → ℂˣ)) ∂μ) =
      principalSeriesCharacter ℂ 2 χ d *
        (principalSeriesCharacter ℂ 2 χ ![1, a] * ((‖(a : ℂ)‖ ^ 2 : ℝ) : ℂ)) *
          kpRankTwoGaussComplexJacquetIntegral μ (fun y => ψ ((a : ℂ) * y)) F := by
  let t := diagonalUnits (![a, 1] : Fin 2 → ℂˣ)
  let d' : Fin 2 → ℂˣ := ![1, a]
  let c := principalSeriesCharacter ℂ 2 χ d * principalSeriesCharacter ℂ 2 χ d'
  let f (y : ℂ) := ψ ((a : ℂ) * y) * F (w₀ * u y)
  have hdiag (b : Fin 2 → ℂˣ) (g : G) :
      F (diagonalUnits b * g) = principalSeriesCharacter ℂ 2 χ b * F g := by
    simpa using hF.2 b (1 : upperUnipotent 2 ℂ) g
  have hpoint (y : ℂ) : ψ ((a : ℂ) * y) * F (diagonalUnits d * w₀ * u ((a : ℂ) * y) * t) =
      c * f y := by
    have hmul :
        diagonalUnits d * w₀ * u ((a : ℂ) * y) * t =
          diagonalUnits d * (diagonalUnits d' * (w₀ * u y)) := by
      calc
        _ = diagonalUnits d * (w₀ * (u ((a : ℂ) * y) * t)) := by simp only [mul_assoc]
        _ = diagonalUnits d * (w₀ * (t * u y)) := by rw [upper_root_mul_diagonal]
        _ = _ := by rw [← mul_assoc w₀ t, w₀_mul_diagonal, mul_assoc]
    rw [hmul, hdiag, hdiag]
    simp only [c, f]
    ring
  have hpre :
      (∫ x, ψ x * F (diagonalUnits d * w₀ * u x * t) ∂μ) =
        ∫ x, c * f (((a⁻¹ : ℂˣ) : ℂ) * x) ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simpa only [← mul_assoc (a : ℂ), Units.mul_inv, one_mul] using
      hpoint (((a⁻¹ : ℂˣ) : ℂ) * x)
  change (∫ x, ψ x * F (diagonalUnits d * w₀ * u x * t) ∂μ) = _
  rw [hpre, integral_const_mul, integral_mul_inv μ a f]
  simp only [c, d', f, kpRankTwoGaussComplexJacquetIntegral, mul_assoc]

end Langlands.KazhdanPatterson
