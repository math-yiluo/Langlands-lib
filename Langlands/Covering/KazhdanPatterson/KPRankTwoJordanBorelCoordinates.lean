import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanMeasures

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 260000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open scoped Classical _root_.Matrix NNReal
open Langlands.Global Langlands.Global.PrimitiveAdelicHeight
  Langlands.Global.AdelicBlockDeterminantCharacter Langlands.Global.NormOneIdeleClass
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits diagonalMatrixUnits_val)

variable (F : Type) [Field F] [NumberField F]
local notation "N" => AdelicGL.determinantNormOne F 2
local notation "Z" => jordanCentralizer F
local notation "v" => IdeleAbsoluteValue.full F
local notation "δ" => diagonalMatrixUnits (n := Fin 2) (Adeles F)
local notation "B₀" => GeneralLinear.upperTriangularSubgroup 2 (Adeles F)

/-- Upper triangular matrices in the determinant-norm-one group. -/
def jordanBorel : Subgroup (↥N) := (B₀).subgroupOf N
local notation "B" => jordanBorel F

theorem isClosed_jordanBorel : IsClosed (B : Set (↥N)) :=
  (isClosed_adelicUpperTriangular F 2).preimage continuous_subtype_val

theorem jordanCentralizer_le_borel : Z ≤ B := by
  intro y hy
  obtain ⟨x,hx⟩ := (show y.val ∈ jordanCoordinates.range from hy)
  change y.val.val.IsUpperTriangular
  rw [← hx,jordanCoordinates_val]
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | contradiction

/-- The diagonal idèles on the norm-one Borel subgroup. -/
def jordanBorelDiagonal : (↥B) →* (Fin 2 → Ideles F) :=
  MonoidHom.mk' (fun g => upperTriangularDiagonal F 2 ⟨g.val.val,g.property⟩) fun g h => by
    have hg : g.val.val.val 1 0 = 0 := (show g.val.val.val.IsUpperTriangular from g.property) (by decide)
    have hh : h.val.val.val 1 0 = 0 := (show h.val.val.val.IsUpperTriangular from h.property) (by decide)
    funext i
    apply Units.ext
    change (g.val.val.val * h.val.val.val) i i = g.val.val.val i i * h.val.val.val i i
    fin_cases i <;> simp [Matrix.mul_apply,Fin.sum_univ_two,hg,hh]

local notation "d" => jordanBorelDiagonal F

theorem continuous_jordanBorelDiagonal : Continuous (d) :=
  (continuous_upperTriangularDiagonal F 2).comp
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun x : B => x.property)

/-- The ratio is oriented so conjugating the standard shear by `g` multiplies
its parameter by the ratio. -/
def jordanRatio : (↥B) →* Ideles F :=
  MonoidHom.mk' (fun g => d g 1 / d g 0) fun g h => by
    simp only [map_mul,Pi.mul_apply,mul_div_mul_comm]

theorem continuous_jordanRatio : Continuous (jordanRatio F) := by
  change Continuous fun g : B => d g 1 / d g 0
  simp only [div_eq_mul_inv]
  exact ((continuous_apply (1 : Fin 2)).comp (continuous_jordanBorelDiagonal F)).mul
    ((continuous_apply (0 : Fin 2)).comp (continuous_jordanBorelDiagonal F)).inv

theorem jordanRatio_eq_one (g : B) : jordanRatio F g = 1 ↔ g.val ∈ Z := by
  change d g 1 / d g 0 = 1 ↔ _
  rw [div_eq_one]
  constructor
  · intro h
    have he : g.val.val.val 1 1 = g.val.val.val 0 0 := congrArg Units.val h
    have hz : g.val.val.val 1 0 = 0 := (show g.val.val.val.IsUpperTriangular from g.property) (by decide)
    rw [mem_jordanCentralizer]
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [splitShear, Matrix.mul_apply, Fin.sum_univ_two, he, hz, add_comm]
  intro h
  obtain ⟨x,hx⟩ := (show g.val.val ∈ jordanCoordinates.range from h)
  apply Units.ext
  change g.val.val.val 1 1 = g.val.val.val 0 0
  rw [← hx,jordanCoordinates_val]
  rfl

theorem splitLog_mul (x y : Ideles F) : splitLog F (x * y) = splitLog F x + splitLog F y := by
  simp only [splitLog,map_mul,Units.val_mul,NNReal.coe_mul]
  exact Real.log_mul (IdeleAbsoluteValue.full_pos F _).ne' (IdeleAbsoluteValue.full_pos F _).ne'

theorem continuous_splitLog : Continuous (splitLog F) :=
  (continuous_subtype_val.comp (Units.continuous_val.comp (v).continuous)).log
    (fun x => (IdeleAbsoluteValue.full_pos F x).ne')

/-- Diagonal section of the ratio with scalar chosen to impose norm one. -/
def jordanDiagonal (t : Ideles F) : Fin 2 → Ideles F :=
  let s := splitIdele F (-(splitLog F t) / 2)
  ![s, s * t]
local notation "D" => jordanDiagonal F

theorem jordanDiagonal_norm (t : Ideles F) : determinantNorm F 2 (δ (D t)) = 1 := by
  rw [determinantNorm_idele_diagonal,← map_mul]
  have he : splitLog F (D t 0 * D t 1) = 0 := by
    simp only [jordanDiagonal,Matrix.cons_val_zero,Matrix.cons_val_one,splitLog_mul,splitLog_splitIdele]
    ring
  apply Units.ext
  apply NNReal.eq
  change ((v (D t 0 * D t 1) : ℝ≥0) : ℝ) = 1
  rw [← Real.exp_log (IdeleAbsoluteValue.full_pos F _)]
  exact (congrArg Real.exp he).trans Real.exp_zero

/-- A multiplicative right inverse of the idèle ratio. -/
def jordanSection : Ideles F →* (↥B) :=
  MonoidHom.mk' (fun t => ⟨⟨δ (D t),jordanDiagonal_norm F t⟩,Matrix.blockTriangular_diagonal _⟩)
    fun t s => by
      apply Subtype.ext
      apply Subtype.ext
      change δ (D (t * s)) = δ (D t) * δ (D s)
      rw [← map_mul]
      apply congrArg (δ)
      funext i
      have he : -(splitLog F (t * s)) / 2 = -(splitLog F t) / 2 + -(splitLog F s) / 2 := by
        rw [splitLog_mul]; ring
      fin_cases i <;> simp [jordanDiagonal,he,splitIdele_add,mul_mul_mul_comm]

local notation "a" => jordanSection F

theorem continuous_jordanSection : Continuous (a) := by
  have hs := (continuous_splitIdele F).comp ((continuous_splitLog F).neg.div_const 2)
  have ht : Continuous (D) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact hs
    · exact hs.mul continuous_id
  exact ((continuous_idele_diagonal F).comp ht).subtype_mk _ |>.subtype_mk _

theorem jordanRatio_section (t : Ideles F) : jordanRatio F (a t) = t := by
  have hd (i : Fin 2) : d (a t) i = D t i := Units.ext (Matrix.diagonal_apply_eq _ _)
  change d (a t) 1 / d (a t) 0 = _
  rw [hd,hd]
  exact mul_div_cancel_left _ _

theorem jordanSection_shear (t : Ideles F) (x : Adeles F) :
    (a t).val.val⁻¹ * splitShear x * (a t).val.val = splitShear (t.val * x) := by
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  change splitShear x * δ (D t) = δ (D t) * splitShear (t.val * x)
  apply Units.ext
  rw [Units.val_mul,Units.val_mul,diagonalMatrixUnits_val]
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [splitShear,jordanDiagonal,mul_comm,mul_left_comm,mul_assoc]

/-- The norm-one Borel as the idèle section times the Jordan centralizer. -/
def jordanBorelChart : (Ideles F × (↥Z)) ≃ₜ (↥B) where
  toFun p := ⟨(a p.1).val * p.2.val, (B).mul_mem (a p.1).property (jordanCentralizer_le_borel F p.2.property)⟩
  invFun g := (jordanRatio F g, ⟨(a (jordanRatio F g)).val⁻¹ * g.val,
    (jordanRatio_eq_one F ((a (jordanRatio F g))⁻¹ * g)).mp (by
      rw [map_mul,map_inv,jordanRatio_section,inv_mul_cancel])⟩)
  left_inv p := by
    let z : B := ⟨p.2.val,jordanCentralizer_le_borel F p.2.property⟩
    have he : jordanRatio F (a p.1 * z) = p.1 := by
      rw [map_mul,jordanRatio_section,(jordanRatio_eq_one F z).mpr p.2.property,mul_one]
    refine Prod.ext he (Subtype.ext ?_)
    change (a (jordanRatio F (a p.1 * z))).val⁻¹ * ((a p.1).val * p.2.val) = p.2.val
    rw [he,inv_mul_cancel_left]
  right_inv g := Subtype.ext (mul_inv_cancel_left _ _)
  continuous_toFun := (((continuous_subtype_val.comp (continuous_jordanSection F)).comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  continuous_invFun := (continuous_jordanRatio F).prodMk
    ((((continuous_subtype_val.comp (continuous_jordanSection F)).comp (continuous_jordanRatio F)).inv.mul
      continuous_subtype_val).subtype_mk _)

end Langlands.KazhdanPatterson.RankTwoMoments
