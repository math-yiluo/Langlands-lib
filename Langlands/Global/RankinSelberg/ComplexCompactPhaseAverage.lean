import Langlands.Global.RankinSelberg.ComplexCompactDiracWeight
import Langlands.Global.RankinSelberg.ComplexStandardCompactBanachAction
import Mathlib.Analysis.Complex.Circle

/-! # Diagonal phase averaging on the unitary degree filtration -/

noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.Operator
open scoped Langlands.Global.RankinSelbergGlobal.ComplexCompactDirac

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.RankinSelbergGlobal.ComplexCompactDirac

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
open ComplexStandardCompactBanach (compactRestriction compactRestriction_apply)
open ComplexPrincipalSeriesExtension (phaseMatrix phaseMatrix_val phaseMatrix_one phaseMatrix_mul)
open ComplexGramFormula (phaseUnit phaseUnit_val norm_phaseUnit)
open UnitaryFinitePolynomial

variable {n : ℕ}
local notation "U" => Matrix.unitaryGroup (Fin n) ℂ
local notation "T" => Fin n → Circle

/-- Left phase covariance for a compact profile in the inducing principal series. -/
def IsPhaseCovariant (ds : List ComplexCharacterData) (φ : U → ℂ) : Prop :=
  ∀ (a : Fin n → ℂˣ) (k : U), φ (phaseMatrix a * k) = phaseCharacter ds a * φ k

theorem compactRestriction_phaseCovariant (ds : List ComplexCharacterData)
    (f : complexStandardModule n ds) : IsPhaseCovariant ds (compactRestriction ds f) := by
  intro a k
  have ha : Unitary.toUnits (phaseMatrix a) = Iwasawa.diagonalUnits (fun i => phaseUnit (a i)) :=
    Units.ext (phaseMatrix_val a)
  rw [compactRestriction_apply, map_mul, ha]
  simpa only [phaseCharacter, compactRestriction_apply, Subgroup.coe_one, mul_one] using
    f.property.2 (fun i => phaseUnit (a i)) 1 (Unitary.toUnits k)

local instance torusMeasurableSpace (n : ℕ) : MeasurableSpace (Fin n → Circle) := borel _
local instance torusBorelSpace (n : ℕ) : BorelSpace (Fin n → Circle) := ⟨rfl⟩

private def torusHaar (n : ℕ) : Measure (Fin n → Circle) := Measure.haarMeasure ⊤

private instance (n : ℕ) : IsProbabilityMeasure (torusHaar n) :=
  ⟨by rw [← TopologicalSpace.PositiveCompacts.coe_top]; exact Measure.haarMeasure_self⟩

private instance (n : ℕ) : (torusHaar n).IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _

private def diagonalCircle (n : ℕ) : (Fin n → Circle) →* Matrix.unitaryGroup (Fin n) ℂ where
  toFun t := phaseMatrix fun i => Circle.toUnits (t i)
  map_one' := by simp only [Pi.one_apply, map_one, phaseMatrix_one]
  map_mul' t s := by simp only [Pi.mul_apply, map_mul, phaseMatrix_mul]

private theorem diagonalCircle_val (t : T) :
    (diagonalCircle n t).val = Matrix.diagonal (fun i => (t i : ℂ)) := by
  change (phaseMatrix (fun i => Circle.toUnits (t i))).val = _
  rw [phaseMatrix_val]
  congr 1
  funext i
  rw [phaseUnit_val]
  change (t i : ℂ) / (‖(t i : ℂ)‖ : ℂ) = _
  simp

private theorem continuous_diagonalCircle : Continuous (diagonalCircle n) := by
  apply Continuous.subtype_mk
  change Continuous (fun t : T => (diagonalCircle n t).val)
  simp_rw [diagonalCircle_val]
  apply continuous_matrix
  intro i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq]
    exact continuous_subtype_val.comp (continuous_apply i : Continuous (fun t : T => t i))
  · simpa [hij] using (continuous_const : Continuous (fun _ : T => (0 : ℂ)))

private theorem angularPolynomial_diagonalCircle (ds : List ComplexCharacterData) (a : T) :
    angularPolynomial ds (diagonalCircle n a).val = phaseCharacter ds (fun i => Circle.toUnits (a i)) :=
  angularPolynomial_phaseMatrix ds (fun i => Circle.toUnits (a i))

private def torusCharacter (ds : List ComplexCharacterData) : T →* ℂ where
  toFun a := angularPolynomial ds (diagonalCircle n a).val
  map_one' := by rw [map_one, OneMemClass.coe_one, angularPolynomial_one]
  map_mul' a b := by
    rw [map_mul, Submonoid.coe_mul, diagonalCircle_val a,
      angularPolynomial_diagonal_mul, ← diagonalCircle_val a]

private theorem norm_torusCharacter (ds : List ComplexCharacterData) (a : T) :
    ‖torusCharacter ds a‖ = 1 :=
  ((congrArg norm (angularPolynomial_diagonalCircle ds a))).trans (norm_phaseCharacter ds _)

private theorem continuous_torusCharacter (ds : List ComplexCharacterData) :
    Continuous (torusCharacter (n := n) ds) :=
  (continuous_angularPolynomial ds).comp (continuous_subtype_val.comp continuous_diagonalCircle)

private def circlePhases (a : Fin n → ℂˣ) : T :=
  fun i => ⟨(phaseUnit (a i) : ℂ), mem_sphere_zero_iff_norm.mpr (norm_phaseUnit (a i))⟩

private theorem diagonalCircle_circlePhases (a : Fin n → ℂˣ) :
    diagonalCircle n (circlePhases a) = phaseMatrix a :=
  Subtype.ext (by rw [diagonalCircle_val, phaseMatrix_val]; rfl)

private theorem torusCharacter_circlePhases (ds : List ComplexCharacterData) (a : Fin n → ℂˣ) :
    torusCharacter ds (circlePhases a) = phaseCharacter ds a := by
  change angularPolynomial ds (diagonalCircle n (circlePhases a)).val = _
  rw [diagonalCircle_circlePhases]
  exact angularPolynomial_phaseMatrix ds a

private def phaseTranslate (ds : List ComplexCharacterData) (ψ : C(U, ℂ)) (a : T) : C(U, ℂ) :=
  torusCharacter ds a • ψ.comp ⟨fun x => diagonalCircle n a * x, continuous_const.mul continuous_id⟩

private theorem phaseTranslate_apply (ds : List ComplexCharacterData) (ψ : C(U, ℂ)) (a : T) (x : U) :
    phaseTranslate ds ψ a x = torusCharacter ds a * ψ (diagonalCircle n a * x) := rfl

private theorem continuous_phaseTranslate (ds : List ComplexCharacterData) (ψ : C(U, ℂ)) :
    Continuous (phaseTranslate ds ψ) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : T × U => torusCharacter ds p.1 * ψ (diagonalCircle n p.1 * p.2))
  exact ((continuous_torusCharacter ds).comp continuous_fst).mul
    (ψ.continuous.comp ((continuous_diagonalCircle.comp continuous_fst).mul continuous_snd))

private theorem integrable_phaseTranslate (ds : List ComplexCharacterData) (ψ : C(U, ℂ)) :
    Integrable (phaseTranslate ds ψ) (torusHaar n) :=
  (continuous_phaseTranslate ds ψ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Haar projection to the inverse phase character along left diagonal translation. -/
def phaseAverage (ds : List ComplexCharacterData) (ψ : C(U, ℂ)) : C(U, ℂ) :=
  ∫ a, phaseTranslate ds ψ a ∂torusHaar n

private theorem phaseAverage_apply (ds : List ComplexCharacterData) (ψ : C(U, ℂ)) (x : U) :
    phaseAverage ds ψ x = ∫ a, torusCharacter ds a * ψ (diagonalCircle n a * x) ∂torusHaar n := by
  change (ContinuousMap.evalCLM ℂ (M := ℂ) x) (∫ a, phaseTranslate ds ψ a ∂torusHaar n) = _
  rw [← (ContinuousMap.evalCLM ℂ (M := ℂ) x).integral_comp_comm (integrable_phaseTranslate ds ψ)]
  rfl

theorem phaseAverage_apply_of_forall (ds : List ComplexCharacterData) (ψ : C(U, ℂ)) (x : U)
    {z : ℂ} (h : ∀ a : Fin n → ℂˣ, phaseCharacter ds a * ψ (phaseMatrix a * x) = z) :
    phaseAverage ds ψ x = z := by
  rw [phaseAverage_apply]
  calc
    _ = ∫ _ : T, z ∂torusHaar n := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun a => ?_
      change angularPolynomial ds (diagonalCircle n a).val * ψ (diagonalCircle n a * x) = z
      rw [angularPolynomial_diagonalCircle]
      exact h (fun i => Circle.toUnits (a i))
    _ = z := by simp

theorem phaseAverage_covariant (ds : List ComplexCharacterData) (ψ : C(U, ℂ)) :
    IsInversePhaseCovariant ds (phaseAverage ds ψ) := by
  intro a x
  let b := circlePhases a
  have hb : torusCharacter ds b ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_torusCharacter]; exact one_ne_zero)
  rw [← diagonalCircle_circlePhases, ← torusCharacter_circlePhases, phaseAverage_apply, phaseAverage_apply]
  calc
    _ = ∫ t, (torusCharacter ds b)⁻¹ *
          (torusCharacter ds (t * b) * ψ (diagonalCircle n (t * b) * x)) ∂torusHaar n := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun t => ?_
      dsimp only
      rw [map_mul (torusCharacter ds), map_mul (diagonalCircle n), mul_assoc (diagonalCircle n t)]
      field_simp
      rfl
    _ = _ := by
      rw [integral_const_mul, integral_mul_right_eq_self
        (fun t => torusCharacter ds t * ψ (diagonalCircle n t * x)) b]

theorem phaseAverage_mem_continuousDegree (ds : List ComplexCharacterData)
    {N : ℕ} {ψ : C(U, ℂ)} (hψ : ψ ∈ continuousDegree n N) :
    phaseAverage ds ψ ∈ continuousDegree n N := by
  let W := continuousDegree n N
  exact (W.restrictScalars ℝ).convex.integral_mem W.closed_of_finiteDimensional
    (Filter.Eventually.of_forall fun a => W.smul_mem (torusCharacter ds a)
      (mem_continuousDegree.mpr (left_mem_degreeLE (mem_continuousDegree.mp hψ) (diagonalCircle n a))))
    (integrable_phaseTranslate ds ψ)

theorem norm_phaseAverage_le (ds : List ComplexCharacterData) (ψ : C(U, ℂ)) :
    ‖phaseAverage ds ψ‖ ≤ ‖ψ‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg ψ)).mpr
  intro x
  rw [phaseAverage_apply]
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const (μ := torusHaar n)
    (Filter.Eventually.of_forall fun a => by
      rw [norm_mul, norm_torusCharacter, one_mul]
      exact ψ.norm_coe_le_norm (diagonalCircle n a * x))

theorem phaseAverage_sub_le (ds : List ComplexCharacterData) (ψ : C(U, ℂ)) (x y : U)
    {B : ℝ} (hB : ∀ a : Fin n → ℂˣ, ‖ψ (phaseMatrix a * x) - ψ (phaseMatrix a * y)‖ ≤ B) :
    ‖phaseAverage ds ψ x - phaseAverage ds ψ y‖ ≤ B := by
  let f (z : U) (a : T) := torusCharacter ds a * ψ (diagonalCircle n a * z)
  have hi (z : U) : Integrable (f z) (torusHaar n) :=
    (((continuous_torusCharacter ds).mul
      (ψ.continuous.comp (continuous_diagonalCircle.mul continuous_const)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [phaseAverage_apply, phaseAverage_apply, ← integral_sub (hi x) (hi y)]
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := torusHaar n) (f := fun a => f x a - f y a)
      (Filter.Eventually.of_forall fun a => by
        change ‖torusCharacter ds a * _ - torusCharacter ds a * _‖ ≤ B
        rw [← mul_sub, norm_mul, norm_torusCharacter, one_mul]
        exact hB (fun i => Circle.toUnits (a i)))

/-- Phase averaging leaves the bilinear pairing against an inducing-phase profile unchanged. -/
theorem integral_mul_phaseAverage (ds : List ComplexCharacterData) (κ ψ : C(U, ℂ))
    (hκ : IsPhaseCovariant ds κ) :
    (∫ x, κ x * phaseAverage ds ψ x ∂Langlands.Global.RankinSelbergGlobal.ComplexGodement.compactMatrixHaar n) = ∫ x, κ x * ψ x ∂Langlands.Global.RankinSelbergGlobal.ComplexGodement.compactMatrixHaar n := by
  let B := ((ContinuousMap.evalCLM ℂ (M := ℂ) (1 : U)).comp
    (leftConvolution (Langlands.Global.RankinSelbergGlobal.ComplexGodement.compactMatrixHaar n) κ)).comp
      (ContinuousMap.compCLM ℂ ℂ (⟨Inv.inv, continuous_inv⟩ : C(U, U)))
  have hB (f : C(U, ℂ)) : B f = ∫ x, κ x * f x ∂Langlands.Global.RankinSelbergGlobal.ComplexGodement.compactMatrixHaar n := by
    change leftConvolution (Langlands.Global.RankinSelbergGlobal.ComplexGodement.compactMatrixHaar n) κ (f.comp ⟨Inv.inv, continuous_inv⟩) 1 = _
    simp only [leftConvolution_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk, mul_one, inv_inv]
  have htranslate (a : T) : B (phaseTranslate ds ψ a) = B ψ := by
    simp only [hB]
    calc
      _ = ∫ x, κ (diagonalCircle n a * x) * ψ (diagonalCircle n a * x) ∂Langlands.Global.RankinSelbergGlobal.ComplexGodement.compactMatrixHaar n := by
        apply integral_congr_ae
        refine Filter.Eventually.of_forall fun x => ?_
        dsimp only
        rw [phaseTranslate_apply]
        change _ = κ (phaseMatrix (fun i => Circle.toUnits (a i)) * x) * _
        rw [hκ]
        change _ * (angularPolynomial ds (diagonalCircle n a).val * _) = _
        rw [angularPolynomial_diagonalCircle]
        ring
      _ = _ := integral_mul_left_eq_self (fun x => κ x * ψ x) (diagonalCircle n a)
  calc
    _ = B (phaseAverage ds ψ) := (hB _).symm
    _ = ∫ a, B (phaseTranslate ds ψ a) ∂torusHaar n :=
      (B.integral_comp_comm (integrable_phaseTranslate ds ψ)).symm
    _ = ∫ _ : T, B ψ ∂torusHaar n := by
      exact integral_congr_ae (Filter.Eventually.of_forall htranslate)
    _ = B ψ := by simp
    _ = _ := hB ψ

end Langlands.Global.RankinSelbergGlobal.ComplexCompactDirac
