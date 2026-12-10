import Langlands.Representation.GodementJacquet.RectangularDeterminantTestFamily
import Langlands.Representation.GodementJacquet.RowFrameCutoffAverage
import Langlands.Representation.GodementJacquet.RowFrameDescent
import Langlands.Representation.NormalizedIntertwining.Archimedean.TwoBlockOpenCellTest

/-!
# Continued two-block integrals from rectangular determinant tests

The determinant weight cancels the covariance under changes of lower row basis.
Integrating the cutoff along a row fiber recovers the open-cell integral.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise NNReal

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.GodementJacquet
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet.OpenCell
open Langlands.RankinSelberg.GLDeterminantDensity

variable {K : Type} [RCLike K] [MeasurableSpace K] {r t : ℕ}

local notation "Sq[" n "]" => Matrix (Fin n) (Fin n) K
local notation "S" => Sq[(r + 1) + (t + 1)]
local notation "A₀" => Sq[t + 1]
local notation "X₀" => Matrix (Fin (t + 1)) (Fin (r + 1)) K
local notation "G" => Langlands.GeneralLinear (r + t + 2) K
local notation "G₀" => Langlands.GeneralLinear (t + 1) K
local notation "e" => GeneralLinear.reindex (R := K) (twoBlockRowIndex r t)

local instance openCellGLMeasurable (b : ℕ) : MeasurableSpace (GeneralLinear b K) := borel _
local instance openCellGLBorel (b : ℕ) : BorelSpace (GeneralLinear b K) := ⟨rfl⟩

/-- The two-block open cell after a fixed right translate, in consecutive block coordinates. -/
def twoBlockOpenCellMatrix (g : G) (X : X₀) : S :=
  (e (openCellWeyl K r t * openCellUnipotent K r t X * g)).val

variable (r t) in
/-- The compact determinant test continuation yields the normalized open-cell
integral when its determinant weight cancels the row-basis covariance. -/
def TwoBlockOpenCellIntegralFor (χ : K →*₀ ℝ≥0)
    (w : (b : ℕ) → ℂ → Sq[b] → ℂ) (N : ℕ → ℂ → ℂ) : Prop :=
  RectangularDeterminantTestFamilyFor χ w N →
  ∀ (μ : Measure A₀) [μ.IsAddHaarMeasure] (ρ : Measure X₀) [ρ.IsAddHaarMeasure] [SFinite ρ],
    let η := weightedRestriction (t + 1) χ μ
    η.IsHaarMeasure → η.IsMulRightInvariant →
    ∀ (g : G) (z : ℂ → ℂ) (F : ℂ × S → ℂ), Differentiable ℂ z →
      ContDiffOn ℝ ∞ F (univ ×ˢ {M | IsUnit M}) →
      (∀ M, IsUnit M → Differentiable ℂ (fun u => F (u, M))) →
      (∀ u (M M' : S), IsUnit M → IsUnit M' →
        trailingBlockRows (a := r + 1) (b := t + 1) M = trailingBlockRows M' →
        F (u, M) = F (u, M')) →
      (∀ u, 0 < (z u).re → ∀ (A : G₀) (M M' : S), IsUnit M → IsUnit M' →
        trailingBlockRows (a := r + 1) (b := t + 1) M' = A.val * trailingBlockRows M →
        (↑(χ A.val.det ^ (t + 1 + (r + 1))) : ℂ) * (F (u, M') * w (t + 1) (z u) A.val) =
          F (u, M)) →
      ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ ∀ u, 0 < (z u).re →
        Integrable (fun X => F (u, twoBlockOpenCellMatrix g X)) ρ ∧
        H u = N (t + 1) (z u) * ∫ X, F (u, twoBlockOpenCellMatrix g X) ∂ρ

set_option maxHeartbeats 900000 in
variable (r t) in
theorem twoBlockOpenCellIntegral (χ : K →*₀ ℝ≥0)
    (w : (b : ℕ) → ℂ → Sq[b] → ℂ) (N : ℕ → ℂ → ℂ) :
    TwoBlockOpenCellIntegralFor r t χ w N := by
  intro hrect μ hμ ρ hρ hρs η hη hηr g z F hz hF hFh hfiber hcov
  have : SecondCountableTopology A₀ :=
    inferInstanceAs (SecondCountableTopology (Fin (t + 1) → Fin (t + 1) → K))
  have : LocallyCompactSpace A₀ :=
    inferInstanceAs (LocallyCompactSpace (Fin (t + 1) → Fin (t + 1) → K))
  have he := Langlands.RankinSelberg.isOpenEmbedding_generalLinear_val (K := K) (t + 1)
  have : LocallyCompactSpace G₀ := he.locallyCompactSpace
  have : SecondCountableTopology G₀ := he.isInducing.secondCountableTopology
  have : SigmaFinite η := inferInstance
  obtain ⟨φ, C, hφ, hφc, _, hφrank, hC, hφint⟩ :=
    rowFrameCutoffAverage (a := r + 1) (b := t + 1) η
  obtain ⟨Φ, hΦ, hΦh, hΦc, hΦv⟩ := rowFrameDescent (K := K) (r + 1) (t + 1)
    φ F hφ hφc hφrank hF hFh hfiber
  obtain ⟨Ψ, hΨ, hΨh, hΨc, hΨv⟩ :=
    twoBlockOpenCellTest (K := K) r t g Φ hΦ hΦh hΦc
  obtain ⟨J, hJ, hJv⟩ := hrect (t + 1) (r + 1) (Nat.succ_pos t) μ ρ Ψ hΨ hΨh hΨc
  have hC0 : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC.ne'
  refine ⟨fun u => (C : ℂ)⁻¹ * J (u, z u),
    (hJ.comp (differentiable_id.prodMk hz)).const_mul (C : ℂ)⁻¹, fun u hu => ?_⟩
  obtain ⟨hi, hvalue⟩ := hJv u (z u) hu
  let M (X : X₀) := twoBlockOpenCellMatrix g X
  let Y (X : X₀) := trailingBlockRows (a := r + 1) (b := t + 1) (M X)
  let f (X : X₀) := F (u, M X)
  let L := rectangularDeterminantWeightedTest χ (b := t + 1) (a := r + 1)
    (fun p => Ψ (u, p) * w (t + 1) (z u) p.1)
  have hM (X : X₀) : IsUnit (M X) := Units.isUnit _
  have hY (X : X₀) : IsUnit (rectangularRowGram (Y X)) :=
    isUnit_gram_trailingBlockRows _ (hM X)
  have hL (A : G₀) (X : X₀) : L (A, X) = (φ (A.val * Y X) : ℂ) * f X := by
    have hAY : IsUnit (rectangularRowGram (A.val * Y X)) := by
      rw [rectangularRowGram, Matrix.conjTranspose_mul, ← Matrix.mul_assoc,
        Matrix.mul_assoc A.val, ← rectangularRowGram]
      exact (A.isUnit.mul (hY X)).mul A.isUnit.star
    obtain ⟨T, hT⟩ := exists_appendBlockRows_isUnit (a := r + 1) (A.val * Y X) hAY
    let M' := appendBlockRows T (A.val * Y X)
    have hM' : trailingBlockRows M' = A.val * Y X := trailingBlockRows_appendBlockRows _ _
    have hΦ' := hΦv u M' hT
    rw [hM'] at hΦ'
    have hRows : twoBlockRowProjection (openCellWeyl K r t * openCellUnipotent K r t X * g) =
        Y X := rfl
    change (↑(χ A.val.det ^ (t + 1 + (r + 1))) : ℂ) *
      (Ψ (u, A.val, A.val * X) * w (t + 1) (z u) A.val) = _
    rw [hΨv u A.val X, hRows, hΦ', mul_assoc (φ (A.val * Y X) : ℂ),
      mul_left_comm _ (φ (A.val * Y X) : ℂ), hcov u hu A (M X) M' (hM X) hT hM']
  have hslice (X : X₀) : (∫ A, L (A, X) ∂η) = (C : ℂ) * f X := by
    simp_rw [hL]
    rw [integral_mul_const, integral_complex_ofReal, (hφint _ (hY X)).2]
  have hiL : Integrable L (η.prod ρ) := hi
  have hScaled : Integrable (fun X => (C : ℂ) * f X) ρ := by
    simpa only [hslice] using hiL.integral_prod_right
  refine ⟨(hScaled.const_mul (C : ℂ)⁻¹).congr (ae_of_all _ (fun X => ?_)), ?_⟩
  · change (C : ℂ)⁻¹ * ((C : ℂ) * f X) = f X
    rw [← mul_assoc, inv_mul_cancel₀ hC0, one_mul]
  · change (C : ℂ)⁻¹ * J (u, z u) = N (t + 1) (z u) * ∫ X, f X ∂ρ
    change J (u, z u) = N (t + 1) (z u) * ∫ p, L p ∂η.prod ρ at hvalue
    rw [hvalue, integral_prod_symm L hiL]
    simp_rw [hslice]
    rw [integral_const_mul, mul_left_comm (C : ℂ)⁻¹, ← mul_assoc (C : ℂ)⁻¹,
      inv_mul_cancel₀ hC0, one_mul]

end Langlands.NormalizedIntertwining.Archimedean
