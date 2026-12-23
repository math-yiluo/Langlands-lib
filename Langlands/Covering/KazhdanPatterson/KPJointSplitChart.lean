import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanBorelHaar
import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitSupport

/-! # Diagonal and shear coordinates for the split Borel -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 260000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped _root_.Matrix Classical
open Langlands.Global Langlands.Global.PrimitiveAdelicHeight Langlands.TraceFormula
  Langlands.Global.AdelicBlockDeterminantCharacter
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits diagonalMatrixUnits_val)

variable (F : Type) [Field F] [NumberField F]
local notation "A" => Adeles F
local notation "N" => AdelicGL.determinantNormOne F 2
local notation "B" => jordanBorel F
local notation "Z" => ordinaryDiagonal F
local notation "δ" => diagonalMatrixUnits (n := Fin 2) (Adeles F)
local notation "d" => jordanBorelDiagonal F

/-- The upper unipotent subgroup in determinant norm one. -/
def normOneShear : Multiplicative (Adeles F) →* (↥N) :=
  MonoidHom.mk' (fun t => ⟨splitShear t.toAdd, by
    have h : Matrix.GeneralLinearGroup.det (splitShear t.toAdd) = 1 := by
      apply Units.ext
      simp [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, splitShear]
    change IdeleAbsoluteValue.full F (Matrix.GeneralLinearGroup.det (splitShear t.toAdd)) = 1
    rw [h, map_one]⟩) fun t u => by
      apply Subtype.ext
      change splitShear (t.toAdd + u.toAdd) = splitShear t.toAdd * splitShear u.toAdd
      apply Units.ext
      rw [Units.val_mul]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [splitShear, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

local notation "U" => fun x : A => normOneShear F (Multiplicative.ofAdd x)

theorem continuous_normOneShear : Continuous (fun x : A => (U) x) :=
  continuous_splitShear.subtype_mk _

private theorem diagonal_shear_mem (z : Z) (x : A) : z.val * (U) x ∈ B := by
  apply (B).mul_mem
  · change z.val.val.val.IsUpperTriangular
    rw [← diagonalIdeles_val F z, diagonalMatrixUnits_val]
    exact fun i j h => Matrix.diagonal_apply_ne _ (ne_of_gt h)
  · change (splitShear x).val.IsUpperTriangular
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | contradiction

/-- The off-diagonal entry divided by the first diagonal entry. -/
def splitBorelEntry (g : B) : A := ((d g 0)⁻¹).val * g.val.val.val 0 1

theorem continuous_splitBorelEntry : Continuous (splitBorelEntry F) := by
  have hc : Continuous (fun g : B => g.val.val.val) := Units.continuous_val.comp
    (continuous_subtype_val.comp continuous_subtype_val)
  exact (Units.continuous_coe_inv.comp ((continuous_apply (0 : Fin 2)).comp
      (continuous_jordanBorelDiagonal F))).mul (hc.matrix_elem 0 1)

private theorem splitBorel_decompose (g : B) :
    g.val.val = δ (d g) * splitShear (splitBorelEntry F g) := by
  have h10 : g.val.val.val 1 0 = 0 := (show g.val.val.val.IsUpperTriangular from g.property) (by decide)
  apply Units.ext
  rw [Units.val_mul, diagonalMatrixUnits_val]
  ext i j
  rw [Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [splitShear, splitBorelEntry, h10, ← mul_assoc, Units.mul_inv] <;> rfl

/-- The diagonal factor of a norm-one upper triangular matrix. -/
def splitBorelTorus (g : B) : Z :=
  ⟨g.val * ((U) (splitBorelEntry F g))⁻¹, d g, by
    change δ (d g) = g.val.val * (splitShear (splitBorelEntry F g))⁻¹
    exact (eq_mul_inv_iff_mul_eq.mpr (splitBorel_decompose F g).symm)⟩

private theorem splitBorelEntry_mul (z : Z) (x : A) :
    splitBorelEntry F ⟨z.val * (U) x,diagonal_shear_mem F z x⟩ = x := by
  let g : B := ⟨z.val * (U) x,diagonal_shear_mem F z x⟩
  have he : g.val.val.val = Matrix.diagonal (fun i => (diagonalIdeles F z i).val) * (splitShear x).val := by
    change (z.val.val * splitShear x).val = _
    rw [Units.val_mul, ← diagonalIdeles_val F z, diagonalMatrixUnits_val]
  have hd : d g 0 = diagonalIdeles F z 0 := by
    apply Units.ext
    change g.val.val.val 0 0 = _
    rw [he, Matrix.diagonal_mul]
    exact mul_one _
  change ((d g 0)⁻¹).val * g.val.val.val 0 1 = x
  rw [he, hd, Matrix.diagonal_mul, ← mul_assoc, Units.inv_mul, one_mul]
  rfl

/-- Left diagonal factors followed by additive shear coordinates. -/
def splitBorelChart : (↥Z) × Adeles F ≃ₜ (↥B) where
  toFun p := ⟨p.1.val * (U) p.2, diagonal_shear_mem F p.1 p.2⟩
  invFun g := (splitBorelTorus F g, splitBorelEntry F g)
  left_inv p := by
    refine Prod.ext (Subtype.ext ?_) (splitBorelEntry_mul F p.1 p.2)
    change p.1.val * (U) p.2 * ((U) (splitBorelEntry F ⟨_,diagonal_shear_mem F p.1 p.2⟩))⁻¹ = p.1.val
    rw [splitBorelEntry_mul, mul_inv_cancel_right]
  right_inv g := Subtype.ext (inv_mul_cancel_right _ _)
  continuous_toFun := ((continuous_subtype_val.comp continuous_fst).mul
    ((continuous_normOneShear F).comp continuous_snd)).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.mul
    ((continuous_normOneShear F).comp (continuous_splitBorelEntry F)).inv).subtype_mk _).prodMk
    (continuous_splitBorelEntry F)

private theorem shear_diagonal (x : A) (z : Z) :
    ∃ y : A, (U) x * z.val = z.val * (U) y := by
  let a := diagonalIdeles F z
  refine ⟨((a 0)⁻¹).val * (x * (a 1).val), Subtype.ext ?_⟩
  change splitShear x * z.val.val = z.val.val * splitShear _
  rw [← diagonalIdeles_val F z]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, diagonalMatrixUnits_val]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [splitShear, a, ← mul_assoc, Units.mul_inv]

variable [MeasurableSpace (AdelicGL.determinantNormOne F 2)] [BorelSpace (AdelicGL.determinantNormOne F 2)]
    [T2Space (AdelicGL.determinantNormOne F 2)] [MeasurableSpace (Adeles F)] [BorelSpace (Adeles F)]
    [SecondCountableTopology (Adeles F)]

theorem splitBorelChart_haar (μ : Measure (↥Z)) [IsHaarMeasure μ] [SFinite μ]
    (ν : Measure A) [IsAddHaarMeasure ν] [SFinite ν] :
    IsHaarMeasure ((μ.prod ν).map (splitBorelChart F)) := by
  let : MeasurableSpace (Multiplicative A) := (inferInstance : MeasurableSpace A)
  have : BorelSpace (Multiplicative A) := (inferInstance : BorelSpace A)
  let ν' : Measure (Multiplicative A) := ν
  have : IsHaarMeasure ν' :=
    { toIsFiniteMeasureOnCompacts := (inferInstance : IsFiniteMeasureOnCompacts ν)
      toIsOpenPosMeasure := (inferInstance : IsOpenPosMeasure ν)
      map_mul_left_eq_self x := map_add_left_eq_self ν x.toAdd }
  have : SFinite ν' := (inferInstance : SFinite ν)
  have : SecondCountableTopology (Multiplicative A) := (inferInstance : SecondCountableTopology A)
  refine isHaarMeasure_of_fibre_translations μ ν' (splitBorelChart F) ?_
  intro g
  obtain ⟨⟨u,t⟩,rfl⟩ := (splitBorelChart F).surjective g
  refine ⟨u,fun z => ?_⟩
  obtain ⟨y,hy⟩ := shear_diagonal F t z
  refine ⟨Multiplicative.ofAdd y,fun x => Subtype.ext ?_⟩
  change u.val * (U) t * (z.val * (U) x.toAdd) = u.val * z.val *
    normOneShear F (Multiplicative.ofAdd y * x)
  rw [map_mul, ← mul_assoc, mul_assoc u.val, hy, ← mul_assoc u.val z.val, mul_assoc (u.val * z.val)]
  rfl

end Langlands.KazhdanPatterson.RankTwoMoments
