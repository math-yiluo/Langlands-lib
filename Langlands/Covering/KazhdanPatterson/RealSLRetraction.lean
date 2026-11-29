import Langlands.Global.RankinSelberg.RealIwasawa
import Langlands.GroupTheory.CoveringGroupRetract

/-! # The fibrewise Iwasawa deformation of real special linear matrices -/

namespace Langlands.KazhdanPatterson

open _root_.Langlands.Archimedean (unitaryCompact)
open Global.RankinSelbergGlobal.RealIwasawa
open GeneralLinear (upperUnipotent)
open Matrix (SpecialLinearGroup specialOrthogonalGroup)
open Matrix.SpecialLinearGroup (toGL continuous_toGL toGL_injective)
open Topology unitInterval
open scoped BigOperators

variable {m : ℕ}

local notation "SL" => (SpecialLinearGroup (Fin m) ℝ)
local notation "SO" => (specialOrthogonalGroup (Fin m) ℝ)
local notation "Mat" => (Matrix (Fin m) (Fin m) ℝ)

/-- The standard inclusion of the real special orthogonal group. -/
def realSOInclusion (m : ℕ) : specialOrthogonalGroup (Fin m) ℝ →* SpecialLinearGroup (Fin m) ℝ where
  toFun k := ⟨k.val, (Matrix.mem_specialOrthogonalGroup_iff.mp k.property).2⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

@[fun_prop]
theorem continuous_realSOInclusion (m : ℕ) : Continuous (realSOInclusion m) :=
  continuous_induced_rng.mpr continuous_subtype_val

private theorem det_kpart_of_sl (g : SL) : (kpart (toGL g)).val.val.det = 1 := by
  let b := bpart (toGL g)
  let k := kpart (toGL g)
  have hprod : (b.val * k.val.val).det = 1 :=
    (congrArg (fun h : GeneralLinear m ℝ => h.val.det) (bpart_mul_kpart (toGL g))).trans g.property
  rw [Matrix.det_mul] at hprod
  have hb : 0 < b.val.det := by
    rw [Matrix.det_of_isUpperTriangular (isPosUpper_bpart (toGL g)).1]
    exact Finset.prod_pos fun i _ => (isPosUpper_bpart (toGL g)).2 i
  have hk : 0 < k.val.val.det := by
    by_contra! h
    have h' := mul_nonpos_of_nonneg_of_nonpos hb.le h
    rw [hprod] at h'
    exact (not_le.mpr zero_lt_one) h'
  have horth : k.val.val.transpose * k.val.val = 1 :=
    _root_.Langlands.Archimedean.RealPrincipalSeriesDuality.transpose_mul_self_of_mem k
  have hsq := congrArg Matrix.det horth
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← pow_two] at hsq
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith)

/-- The orthogonal Iwasawa coordinate of an element of real `SL` lies in real `SO`. -/
noncomputable def realSLOrthogonalFactor (g : SL) : SO :=
  ⟨(kpart (toGL g)).val.val, Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(kpart (toGL g)).property, det_kpart_of_sl g⟩⟩

@[fun_prop]
theorem continuous_realSLOrthogonalFactor : Continuous (realSLOrthogonalFactor (m := m)) := by
  exact (Units.continuous_val.comp ((continuous_subtype_val.comp continuous_kpart).comp continuous_toGL)).subtype_mk _

private def scaleUpperMatrix (t : ℝ) (u : upperUnipotent m ℝ) : Mat := 1 + t • (u.val.val - 1)

private theorem scaleUpperMatrix_upper (t : ℝ) (u : upperUnipotent m ℝ) :
    (scaleUpperMatrix t u).IsUpperTriangular := by
  intro i j hij
  have hne : i ≠ j := ne_of_gt (show j < i from hij)
  simp [scaleUpperMatrix, u.property.1 hij, Matrix.one_apply_ne hne]

private theorem scaleUpperMatrix_diag (t : ℝ) (u : upperUnipotent m ℝ) (i : Fin m) :
    scaleUpperMatrix t u i i = 1 := by
  simp [scaleUpperMatrix]

private theorem scaleUpperMatrix_det (t : ℝ) (u : upperUnipotent m ℝ) : (scaleUpperMatrix t u).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (scaleUpperMatrix_upper t u)]
  simp [scaleUpperMatrix_diag]

private def scaleUpper (t : ℝ) (u : upperUnipotent m ℝ) : upperUnipotent m ℝ :=
  ⟨toGL ⟨scaleUpperMatrix t u, scaleUpperMatrix_det t u⟩, scaleUpperMatrix_upper t u, scaleUpperMatrix_diag t u⟩

private theorem continuous_scaleUpper : Continuous (fun p : ℝ × upperUnipotent m ℝ => scaleUpper p.1 p.2) := by
  apply Continuous.subtype_mk
  apply continuous_toGL.comp
  apply continuous_induced_rng.mpr
  change Continuous (fun p : ℝ × upperUnipotent m ℝ => scaleUpperMatrix p.1 p.2)
  unfold scaleUpperMatrix
  have hu : Continuous (fun p : ℝ × upperUnipotent m ℝ => p.2.val.val) :=
    Units.continuous_val.comp (continuous_subtype_val.comp continuous_snd)
  exact continuous_const.add (continuous_fst.smul (hu.sub continuous_const))

@[simp]
private theorem scaleUpper_zero (u : upperUnipotent m ℝ) : scaleUpper 0 u = 1 := by
  apply Subtype.ext
  apply Units.ext
  change scaleUpperMatrix 0 u = 1
  simp [scaleUpperMatrix]

@[simp]
private theorem scaleUpper_one (u : upperUnipotent m ℝ) : scaleUpper 1 u = u := by
  apply Subtype.ext
  apply Units.ext
  change scaleUpperMatrix 1 u = u.val.val
  simp [scaleUpperMatrix]

@[simp]
private theorem scaleUpper_identity (t : ℝ) : scaleUpper t (1 : upperUnipotent m ℝ) = 1 := by
  apply Subtype.ext
  apply Units.ext
  change scaleUpperMatrix t 1 = 1
  simp [scaleUpperMatrix]

private theorem det_upper (u : upperUnipotent m ℝ) : u.val.val.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular u.property.1]
  simp only [show ∀ i, u.val.val i i = 1 from u.property.2, Finset.prod_const_one]

private theorem det_torus (y : Fin m → ℝ) : (torus y).val.det = Real.exp (∑ i, y i) := by
  rw [torus_val, Matrix.det_diagonal, Real.exp_sum]

private theorem sum_alpha_of_sl (g : SL) : ∑ i, alpha (toGL g) i = 0 := by
  have h : (((npart (toGL g)).val.val * (torus (alpha (toGL g))).val) * (kpart (toGL g)).val.val).det = 1 :=
    (congrArg (fun x : GeneralLinear m ℝ => x.val.det) (npart_mul_torus_mul_kpart (toGL g))).trans g.property
  rw [Matrix.det_mul, Matrix.det_mul, det_upper, det_torus, det_kpart_of_sl, one_mul, mul_one,
    ← Real.exp_zero] at h
  exact Real.exp_injective h

private noncomputable def deformedGL (t : I) (g : SL) : GeneralLinear m ℝ :=
  (scaleUpper (t : ℝ) (npart (toGL g))).val * torus ((t : ℝ) • alpha (toGL g)) * (kpart (toGL g)).val

private theorem deformedGL_det (t : I) (g : SL) : (deformedGL t g).val.det = 1 := by
  change (((scaleUpper (t : ℝ) (npart (toGL g))).val.val * (torus ((t : ℝ) • alpha (toGL g))).val) *
    (kpart (toGL g)).val.val).det = 1
  rw [Matrix.det_mul, Matrix.det_mul, det_upper, det_torus, det_kpart_of_sl, one_mul, mul_one]
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_alpha_of_sl, mul_zero, Real.exp_zero]

private noncomputable def deformedSL (t : I) (g : SL) : SL := ⟨(deformedGL t g).val, deformedGL_det t g⟩

private theorem toGL_deformedSL (t : I) (g : SL) : toGL (deformedSL t g) = deformedGL t g :=
  Units.ext rfl

private theorem continuous_deformedSL : Continuous (fun p : I × SL => deformedSL p.1 p.2) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun p : I × SL => (deformedGL p.1 p.2).val)
  apply Units.continuous_val.comp
  let G (p : I × SL) := toGL p.2
  have hG : Continuous G := continuous_toGL.comp continuous_snd
  have ht : Continuous (fun p : I × SL => (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
  have hn := continuous_scaleUpper.comp (ht.prodMk (continuous_npart.comp hG))
  have ha := continuous_torus.comp (ht.smul (continuous_alpha.comp hG))
  have hk := (continuous_subtype_val.comp continuous_kpart).comp hG
  exact ((continuous_subtype_val.comp hn).mul ha).mul hk

private theorem iswasawa_orthogonal (k : SO) : ∃ κ : unitaryCompact ℝ m,
    κ.val = toGL (realSOInclusion m k) := by
  refine ⟨⟨toGL (realSOInclusion m k), ?_⟩, rfl⟩
  exact (Matrix.mem_specialOrthogonalGroup_iff.mp k.property).1

private theorem realSLOrthogonalFactor_inclusion (k : SO) : realSLOrthogonalFactor (realSOInclusion m k) = k := by
  obtain ⟨κ, hκ⟩ := iswasawa_orthogonal k
  apply Subtype.ext
  change (kpart (toGL (realSOInclusion m k))).val.val = k.val
  rw [← hκ]
  have hk := kpart_iwasawa (1 : upperUnipotent m ℝ) (0 : Fin m → ℝ) κ
  rw [Subgroup.coe_one, torus_zero, one_mul, one_mul] at hk
  rw [hk, hκ]
  rfl

private theorem deformedSL_zero (g : SL) : deformedSL 0 g = realSOInclusion m (realSLOrthogonalFactor g) := by
  apply Subtype.ext
  change (deformedGL 0 g).val = (kpart (toGL g)).val.val
  unfold deformedGL
  simp only [show ((0 : I) : ℝ) = 0 from rfl, scaleUpper_zero, zero_smul, torus_zero, Subgroup.coe_one, one_mul]

private theorem deformedSL_one (g : SL) : deformedSL 1 g = g := by
  apply toGL_injective
  rw [toGL_deformedSL]
  simp only [deformedGL, show ((1 : I) : ℝ) = 1 from rfl, scaleUpper_one, one_smul, npart_mul_torus_mul_kpart]

private theorem realSLOrthogonalFactor_deform (t : I) (g : SL) :
    realSLOrthogonalFactor (deformedSL t g) = realSLOrthogonalFactor g := by
  apply Subtype.ext
  change (kpart (toGL (deformedSL t g))).val.val = (kpart (toGL g)).val.val
  rw [toGL_deformedSL, deformedGL, kpart_iwasawa]

private theorem deformedSL_inclusion (t : I) (k : SO) : deformedSL t (realSOInclusion m k) = realSOInclusion m k := by
  obtain ⟨κ, hκ⟩ := iswasawa_orthogonal k
  have hn := npart_iwasawa (1 : upperUnipotent m ℝ) (0 : Fin m → ℝ) κ
  have ha := alpha_iwasawa (1 : upperUnipotent m ℝ) (0 : Fin m → ℝ) κ
  have hk := kpart_iwasawa (1 : upperUnipotent m ℝ) (0 : Fin m → ℝ) κ
  simp only [Subgroup.coe_one, torus_zero, one_mul, hκ] at hn ha hk
  apply toGL_injective
  rw [toGL_deformedSL, deformedGL, hn, ha, hk, scaleUpper_identity, smul_zero, torus_zero,
    Subgroup.coe_one, one_mul, one_mul, hκ]

/-- A fibre-preserving strong deformation of real `SL` onto its special orthogonal subgroup. -/
noncomputable def realSLRetraction (m : ℕ) : CoveringGroupRetraction (realSOInclusion m) where
  continuous_inclusion := continuous_realSOInclusion m
  retract := ⟨realSLOrthogonalFactor, continuous_realSLOrthogonalFactor⟩
  deform := ⟨fun p => deformedSL p.1 p.2, continuous_deformedSL⟩
  retract_inclusion := realSLOrthogonalFactor_inclusion
  deform_zero := deformedSL_zero
  deform_one := deformedSL_one
  retract_deform := realSLOrthogonalFactor_deform
  deform_inclusion := deformedSL_inclusion

end Langlands.KazhdanPatterson
