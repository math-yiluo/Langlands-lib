import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitPlaceShifts
import Langlands.Covering.KazhdanPatterson.KPRankTwoBorelModulus
import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanBorelCoordinates

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.Global Langlands.Global.AdelicBlockDeterminantCharacter
open Correspondence CompletionPadic
open scoped Classical NNReal CompactlySupported
open private normalizedAbs_uniformizer from Langlands.Covering.KazhdanPatterson.KPRankTwoBorelModulus
variable {F : Type} [Field F] [NumberField F] (v : FinitePlace F)
local notation "Z" => ordinaryDiagonal F
local notation "T" => C_c(↥Z, ℂ)
local notation "D" => splitPlaceShifts v
set_option quotPrecheck false in
local notation "q" => (padicField v).canonicalTopologicalData.residueCardinality
set_option quotPrecheck false in
local notation "x" => (splitPlaceShifts v).diagonal {0}
set_option quotPrecheck false in
local notation "y" => (splitPlaceShifts v).diagonal {1}

private theorem degree_from_entries (S : Finset (Fin 2)) :
    2 * diagonalDegree F ((D).diagonal S) =
      Real.log ‖(splitPlaceEntries v S 0).val‖ - Real.log ‖(splitPlaceEntries v S 1).val‖ := by
  let z := (D).diagonal S
  have hd : determinantNorm F 2 z.val.val = 1 := z.val.property
  rw [← diagonalIdeles_val F z,determinantNorm_idele_diagonal,← map_mul] at hd
  have h : splitLog F (diagonalIdeles F z 0) + splitLog F (diagonalIdeles F z 1) = 0 := by
    rw [← splitLog_mul,splitLog,hd,Units.val_one,NNReal.coe_one,Real.log_one]
  obtain ⟨c,hc⟩ := splitPlaceShifts_diagonal v S
  have he (i : Fin 2) : splitLog F (diagonalIdeles F z i) =
      splitLog F c + Real.log ‖(splitPlaceEntries v S i).val‖ := by
    rw [show diagonalIdeles F z i = _ from congrFun hc i,splitLog_mul]
    congr 1
    rw [splitLog,IdeleAbsoluteValue.coe_full_finiteIdeleInclusion]
  change 2 * splitLog F (diagonalIdeles F z 0) = _
  linarith [he 0,he 1]

theorem splitPlaceShifts_degree_left : diagonalDegree F x = -uniformizerLog v / 2 := by
  have h := degree_from_entries v {0}
  simp [splitPlaceEntries,Real.log_inv] at h
  change 2 * diagonalDegree F x = -uniformizerLog v at h
  linarith

theorem splitPlaceShifts_degree_right : diagonalDegree F y = -diagonalDegree F x := by
  have h := degree_from_entries v {1}
  simp [splitPlaceEntries,Real.log_inv] at h
  change 2 * diagonalDegree F y = uniformizerLog v at h
  rw [splitPlaceShifts_degree_left]
  linarith

theorem splitPlaceShifts_degree_pos : 0 < diagonalDegree F x := by
  rw [splitPlaceShifts_degree_left]
  exact div_pos (neg_pos.mpr (uniformizerLog_neg v)) (by norm_num)

theorem splitPlaceShifts_degree_det (s : Bool) : diagonalDegree F ((D).detShift s) = 0 := by
  have h : diagonalDegree F (x*y) = 0 := by
    rw [diagonalDegree_mul,splitPlaceShifts_degree_right,add_neg_cancel]
  cases s
  · exact h
  · change diagonalDegree F (x*y)⁻¹ = 0
    have e := diagonalDegree_mul F (x*y) (x*y)⁻¹
    rw [mul_inv_cancel,h,zero_add] at e
    rw [← e,diagonalDegree,splitLog,map_one,Pi.one_apply,map_one,Units.val_one,NNReal.coe_one,Real.log_one]

theorem splitPlaceShifts_exp_degree : Real.exp (diagonalDegree F x) = Real.sqrt q := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast (Nat.zero_lt_one.trans (padicField v).canonicalTopologicalData.residueCardinality_gt_one)
  rw [splitPlaceShifts_degree_left,uniformizerLog,
    ← RankinSelbergGlobal.DeterminantProducts.normalizedAbs_eq_completion_norm F v,
    normalizedAbs_uniformizer,Real.log_inv,neg_neg,← Real.log_sqrt hq.le,Real.exp_log (Real.sqrt_pos.mpr hq)]

variable (F)
/-- Multiply the Abel test by the positive square root of the diagonal modulus. -/
def splitNormalize : T →ₗ[ℂ] T where
  toFun f := {
    toFun := fun z => (Real.exp (diagonalDegree F z) : ℂ) * f z
    continuous_toFun := (Complex.continuous_ofReal.comp (continuous_diagonalDegree F).rexp).mul f.continuous
    hasCompactSupport' := f.hasCompactSupport.mul_left }
  map_add' f g := by ext z; exact mul_add (Real.exp (diagonalDegree F z) : ℂ) (f z) (g z)
  map_smul' c f := by ext z; exact mul_left_comm (Real.exp (diagonalDegree F z) : ℂ) c (f z)

variable {F}

theorem splitNormalize_apply (f : T) (z : Z) : splitNormalize F f z =
    (Real.exp (diagonalDegree F z) : ℂ) * f z := rfl

theorem splitNormalize_rational (f : T) (a : Fin 2 → Fˣ) :
    splitNormalize F f (rationalDiagonal F a) = f (rationalDiagonal F a) := by
  rw [splitNormalize_apply,diagonalDegree_rational F (rationalDiagonal_mem F a),Real.exp_zero,
    Complex.ofReal_one,one_mul]

theorem splitNormalize_trace {f g : T} (z : Z) (h : g z = q * f (z*x) + f (z*y)) :
    (Real.sqrt q : ℂ)⁻¹ * splitNormalize F g z = splitNormalize F f (z*x) + splitNormalize F f (z*y) := by
  have e : (q : ℂ) = (Real.sqrt q : ℂ) ^ 2 := by
    exact_mod_cast (Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) q)).symm
  have hn : (Real.sqrt q : ℂ) ≠ 0 := by
    rw [← splitPlaceShifts_exp_degree]
    exact_mod_cast (Real.exp_pos _).ne'
  simp only [splitNormalize_apply,h,diagonalDegree_mul,splitPlaceShifts_degree_right,Real.exp_add,
    Real.exp_neg,splitPlaceShifts_exp_degree,Complex.ofReal_mul,Complex.ofReal_inv]
  rw [e]
  field_simp

theorem splitNormalize_det (s : Bool) {f g : T} (z : Z) (h : g z = f (z*(D).detShift s)) :
    splitNormalize F g z = splitNormalize F f (z*(D).detShift s) := by
  rw [splitNormalize_apply,splitNormalize_apply,diagonalDegree_mul,splitPlaceShifts_degree_det,add_zero,h]

end Langlands.KazhdanPatterson.RankTwoMoments
