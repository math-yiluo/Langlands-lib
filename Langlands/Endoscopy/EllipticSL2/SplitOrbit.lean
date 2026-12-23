import Langlands.Endoscopy.EllipticSL2.Dilation
import Langlands.TraceFormula.TwistedOrbitClosedEmbedding

/-! # Regular split conjugacy classes in SL₂ -/

noncomputable section

open scoped MatrixGroups
open Langlands.TraceFormula Topology

namespace Langlands.Endoscopy.EllipticSL2

section Algebra

variable {F : Type} [Field F] {δ : SL(2, F)} {t : Fˣ}

/-- A split torus representative with eigenvalues `t` and `t⁻¹`. -/
def splitRep (t : Fˣ) : SL(2, F) :=
  ⟨!![(t : F), 0; 0, (↑t⁻¹ : F)], by simp [Matrix.det_fin_two]⟩

private theorem conj_splitRep_of_columns (x y z w : F) (hn : x * w - z * y ≠ 0)
    (hx : δ.val 0 0 * x + δ.val 0 1 * y = t * x)
    (hy : δ.val 1 0 * x + δ.val 1 1 * y = t * y)
    (hz : δ.val 0 0 * z + δ.val 0 1 * w = (↑t⁻¹ : F) * z)
    (hw : δ.val 1 0 * z + δ.val 1 1 * w = (↑t⁻¹ : F) * w) :
    ∃ g : SL(2, F), g⁻¹ * δ * g = splitRep t := by
  let D := x * w - z * y
  have hd : D ≠ 0 := hn
  let g : SL(2, F) := ⟨!![x, z / D; y, w / D], by
    rw [Matrix.det_fin_two]
    change x * (w / D) - z / D * y = 1
    rw [← mul_div_assoc, div_mul_eq_mul_div, ← sub_div]
    exact div_self hd⟩
  refine ⟨g, ?_⟩
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [g, splitRep, Matrix.mul_apply, Fin.sum_univ_two, -Units.val_inv_eq_inv_val]
  · rw [hx, mul_comm]
  · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, hz, div_mul_eq_mul_div, mul_comm]
  · rw [hy, mul_comm]
  · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, hw, div_mul_eq_mul_div, mul_comm]

theorem conj_splitRep (ht : (t : F) ≠ ↑t⁻¹)
    (h : δ.val.trace = (t : F) + ↑t⁻¹) :
    ∃ g : SL(2, F), g⁻¹ * δ * g = splitRep t := by
  rw [Matrix.trace_fin_two] at h
  have hd := δ.property
  rw [Matrix.det_fin_two] at hd
  have hp := Units.mul_inv t
  by_cases ha : δ.val 0 0 = (↑t⁻¹ : F)
  · refine conj_splitRep_of_columns (δ.val 0 1) (δ.val 1 1 - ↑t⁻¹)
      (δ.val 0 0 - (t : F)) (δ.val 1 0) ?_ ?_ ?_ ?_ ?_
    · have he : δ.val 0 1 * δ.val 1 0 - (δ.val 0 0 - (t : F)) * (δ.val 1 1 - ↑t⁻¹) =
          ((↑t⁻¹ : F) - t) * (δ.val 0 0 - (t : F)) := by
        linear_combination -hd + (t : F) * h + hp
      rw [he, ha]
      exact mul_ne_zero (sub_ne_zero.mpr ht.symm) (sub_ne_zero.mpr ht.symm)
    · linear_combination δ.val 0 1 * h
    · linear_combination δ.val 1 1 * h - hd + hp
    · linear_combination δ.val 0 0 * h - hd + hp
    · linear_combination δ.val 1 0 * h
  · refine conj_splitRep_of_columns (δ.val 0 0 - ↑t⁻¹) (δ.val 1 0)
      (δ.val 0 1) (δ.val 1 1 - (t : F)) ?_ ?_ ?_ ?_ ?_
    · have he : (δ.val 0 0 - (↑t⁻¹ : F)) * (δ.val 1 1 - (t : F)) - δ.val 0 1 * δ.val 1 0 =
          ((↑t⁻¹ : F) - t) * (δ.val 0 0 - (↑t⁻¹ : F)) := by
        linear_combination hd - (↑t⁻¹ : F) * h - hp
      rw [he]
      exact mul_ne_zero (sub_ne_zero.mpr ht.symm) (sub_ne_zero.mpr ha)
    · linear_combination δ.val 0 0 * h - hd + hp
    · linear_combination δ.val 1 0 * h
    · linear_combination δ.val 0 1 * h
    · linear_combination δ.val 1 1 * h - hd + hp

theorem splitOrbit_eq_trace (ht : (t : F) ≠ ↑t⁻¹) (h : δ.val.trace = (t : F) + ↑t⁻¹) :
    Set.range (fun x : SL(2, F) => twistedConj (MonoidHom.id _) x δ) =
      {γ : SL(2, F) | γ.val.trace = (t : F) + ↑t⁻¹} := by
  ext γ
  constructor
  · rintro ⟨x,rfl⟩
    exact (Matrix.trace_units_conj' (Matrix.SpecialLinearGroup.toGL x) δ.val).trans h
  · intro hγ
    obtain ⟨x,hx⟩ := conj_splitRep ht h
    obtain ⟨y,hy⟩ := conj_splitRep ht (δ := γ) hγ
    refine ⟨x * y⁻¹, ?_⟩
    change (x * y⁻¹)⁻¹ * δ * (x * y⁻¹) = γ
    calc _ = y * (x⁻¹ * δ * x) * y⁻¹ := by group
         _ = γ := by rw [hx, ← hy]; group

end Algebra

attribute [local instance] sl2_locallyCompact sl2_secondCountable

variable {F : Type} [NormedField F] {δ : SL(2, F)} {t : Fˣ}

theorem splitOrbit_closedEmbedding [ProperSpace F] (ht : (t : F) ≠ ↑t⁻¹)
    (h : δ.val.trace = (t : F) + ↑t⁻¹) :
    IsClosedEmbedding (twistedOrbitFunction (MonoidHom.id _) δ id) := by
  apply isClosedEmbedding_twistedOrbitFunction_id _ continuous_id
  rw [splitOrbit_eq_trace ht h]
  refine isClosed_eq ?_ continuous_const
  simp only [Matrix.trace_fin_two]
  fun_prop

theorem dilate_centralizer_splitRep (ht : (t : F) ≠ ↑t⁻¹) (a : Fˣ)
    {x : SL(2, F)} (h : x ∈ orbitCentralizer (splitRep t)) : dilate a x = x := by
  rw [orbitCentralizer, twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff] at h
  have hm := congrArg Subtype.val h
  change (x * splitRep t).val = (splitRep t * x).val at hm
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul] at hm
  have he (i j : Fin 2) := congrArg (fun y : Matrix (Fin 2) (Fin 2) F => y i j) hm
  have h₁ := he 0 1
  have h₂ := he 1 0
  simp [splitRep, Matrix.mul_apply, Fin.sum_univ_two, -Units.val_inv_eq_inv_val] at h₁ h₂
  have hx : x.val 0 1 = 0 := by
    by_contra hn
    exact ht (mul_left_cancel₀ hn (h₁.trans (mul_comm _ _))).symm
  have hy : x.val 1 0 = 0 := by
    by_contra hn
    exact ht (mul_left_cancel₀ hn (h₂.trans (mul_comm _ _)))
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dilate_val, hx, hy]

end Langlands.Endoscopy.EllipticSL2
