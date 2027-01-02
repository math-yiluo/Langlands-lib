import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitPlaceHom
import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitAbelShifts

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.Global Langlands.Global.GeneralLinearGroupPoints Langlands.TraceFormula
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits diagonalMatrixUnits_val)
open Unramified Correspondence CompletionPadic
open scoped Classical NNReal
attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

variable {F : Type} [Field F] [NumberField F] (v : FinitePlace F)
local notation "A" => Adeles F
local notation "N" => AdelicGL.determinantNormOne F 2
local notation "Z" => ordinaryDiagonal F
local notation "K" => jordanCompact F
local notation "L" => FiniteCompletion F v
local notation "G" => FiniteLocalGL F 2 v
local notation "δ" => diagonalMatrixUnits (n := Fin 2) (Adeles F)
local notation "δᵥ" => diagonalMatrixUnits (n := Fin 2) (FiniteCompletion F v)
local notation "U" => fun x : A => normOneShear F (Multiplicative.ofAdd x)
open Unramified.MinusculeCosets
local notation "E" => padicField v
set_option quotPrecheck false in
local notation "ϖ" => (padicField v).canonicalTopologicalData.uniformizerUnit
set_option quotPrecheck false in
local notation "κ" => (padicField v).canonicalTopologicalData.ResidueField
local notation "I" => CosetIndex κ 2 1

/-- Local entries of the inverse diagonal part of an upper triangular representative. -/
def splitPlaceEntries (S : Finset (Fin 2)) (i : Fin 2) : Lˣ :=
  if i ∈ S then ϖ⁻¹ else 1

private def radicalEntry (a : I) : L :=
  (radicalElement a.1.1 (liftCoeff (Unramified.residueLift E) a.1.1 a.2))⁻¹ 0 1

private theorem traceRep_inv (a : I) :
    (splitTraceRep E a)⁻¹ = δᵥ (splitPlaceEntries v a.1.1) * splitShear (radicalEntry v a) := by
  change (radicalElement a.1.1 (liftCoeff (Unramified.residueLift E) a.1.1 a.2) *
    subsetTorus ϖ a.1.1)⁻¹ = _
  rw [mul_inv_rev]
  congr 1
  · rw [inv_eq_iff_eq_inv,← map_inv]
    apply Units.ext
    rw [diagonalMatrixUnits_val]
    ext i j
    rw [subsetTorus_apply,Matrix.diagonal_apply,Pi.inv_apply,splitPlaceEntries]
    by_cases hi : i ∈ a.1.1 <;> simp [hi]
  · apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j
    · rw [radicalElement_inv,radicalElement_apply]
      simp [IsRadicalPair,splitShear]
    · rfl
    · rw [radicalElement_inv,radicalElement_apply]
      simp [IsRadicalPair,splitShear]
    · rw [radicalElement_inv,radicalElement_apply]
      simp [IsRadicalPair,splitShear]

private theorem detRep_inv : (standardDiagonal E 1 2)⁻¹ =
    δᵥ (splitPlaceEntries v {0}) * δᵥ (splitPlaceEntries v {1}) := by
  rw [← map_mul,inv_eq_iff_eq_inv,← map_inv]
  apply Units.ext
  rw [standardDiagonal_val,diagonalMatrixUnits_val]
  congr 1
  funext i
  fin_cases i <;> simp [splitPlaceEntries]

/-- The shift induced by moving the inverse unipotent factor across the input diagonal. -/
def splitPlaceOffset (a : I) (z : Z) : A :=
  ((diagonalIdeles F z 0)⁻¹).val * (splitPlaceAdele v (radicalEntry v a) * (diagonalIdeles F z 1).val)

private theorem shear_across (a : I) (z : Z) :
    (U) (splitPlaceAdele v (radicalEntry v a)) * z.val = z.val * (U) (splitPlaceOffset v a z) := by
  apply Subtype.ext
  change splitShear _ * z.val.val = z.val.val * splitShear _
  rw [← diagonalIdeles_val F z]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, diagonalMatrixUnits_val]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [splitShear,splitPlaceOffset,← mul_assoc,Units.mul_inv]

/-- Abel shifts for the spherical letters at a finite place. -/
def splitPlaceShifts : SplitAbelShifts F E where
  j := splitPlaceHom v
  diagonal S := splitPlaceTorus v (splitPlaceEntries v S)
  offset := splitPlaceOffset v
  compact := splitPlaceHom_compact v
  trace a z := by
    rw [← map_inv,traceRep_inv,map_mul,splitPlaceHom_shear,mul_assoc,shear_across,
      ← mul_assoc,ordinaryDiagonal_commute F z]
    rfl
  det s := by
    have he : (splitPlaceHom v (standardDiagonal E 1 2))⁻¹ =
        (splitPlaceTorus v (splitPlaceEntries v {0}) * splitPlaceTorus v (splitPlaceEntries v {1})).val := by
      rw [← map_inv,detRep_inv,map_mul]
      rfl
    cases s
    · exact he
    · simp only [splitDetRep,ite_true,map_inv,he,Subgroup.coe_inv]

local notation "D" => splitPlaceShifts v

theorem splitPlaceShifts_diagonal (S : Finset (Fin 2)) :
    ∃ c : Ideles F, diagonalIdeles F ((D).diagonal S) =
      fun i => c * finiteIdeleInclusion F v (splitPlaceEntries v S i) := by
  obtain ⟨c,h⟩ := splitPlaceHom_diagonal v (splitPlaceEntries v S)
  exact ⟨c, diagonalIdeles_eq F h⟩

theorem splitPlaceShifts_diagonal_infinite (S : Finset (Fin 2)) (w : InfinitePlace F) :
    infiniteProjection F w (diagonalIdeles F ((D).diagonal S) 0).val =
      infiniteProjection F w (diagonalIdeles F ((D).diagonal S) 1).val := by
  obtain ⟨c,h⟩ := splitPlaceShifts_diagonal v S
  rw [h]
  rfl

theorem splitPlaceShifts_diagonal_finite (S : Finset (Fin 2)) (w : FinitePlace F) (hw : w ≠ v) :
    finiteProjection F w (diagonalIdeles F ((D).diagonal S) 0).val =
      finiteProjection F w (diagonalIdeles F ((D).diagonal S) 1).val := by
  obtain ⟨c,h⟩ := splitPlaceShifts_diagonal v S
  have hu (x : Lˣ) : finiteProjection F w (finiteIdeleInclusion F v x).val = 1 := by
    change Pi.mulSingle v x.val w = 1
    exact Pi.mulSingle_eq_of_ne hw _
  simp only [h,Units.val_mul,map_mul,hu]

theorem splitPlaceShifts_offset_infinite (a : I) (z : Z) (w : InfinitePlace F) :
    infiniteProjection F w ((D).offset a z) = 0 := by
  have hx (x : L) : infiniteProjection F w (splitPlaceAdele v x) = 0 := rfl
  change infiniteProjection F w (splitPlaceOffset v a z) = 0
  rw [splitPlaceOffset,map_mul,map_mul,hx,zero_mul,mul_zero]

theorem splitPlaceShifts_offset_finite (a : I) (z : Z) (w : FinitePlace F) (hw : w ≠ v) :
    finiteProjection F w ((D).offset a z) = 0 := by
  have hx (x : L) : finiteProjection F w (splitPlaceAdele v x) = 0 :=
    RestrictedProduct.single_eq_of_ne (fun w : FinitePlace F => w.adicCompletionIntegers F) x hw
  change finiteProjection F w (splitPlaceOffset v a z) = 0
  rw [splitPlaceOffset,map_mul,map_mul,hx,zero_mul,mul_zero]

end Langlands.KazhdanPatterson.RankTwoMoments
