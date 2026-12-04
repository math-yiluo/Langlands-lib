import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix

/-! # Normalized rank-one projection matrices for complex projective coordinates -/

noncomputable section

open scoped BigOperators

set_option autoImplicit false

namespace Langlands.AlgebraicGeometry.PointTopology

variable {V : Type*} [Fintype V]

/-- The sum of the squared norms of a complex coordinate vector. -/
def coordinateNormSq (z : V → ℂ) : ℝ := ∑ i, Complex.normSq (z i)

/-- The normalizing sum is positive for a nonzero coordinate vector. -/
theorem coordinateNormSq_pos {z : V → ℂ} (hz : z ≠ 0) : 0 < coordinateNormSq z := by
  obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  exact (Complex.normSq_pos.mpr hj).trans_le (Finset.single_le_sum
    (fun i _ => Complex.normSq_nonneg (z i)) (Finset.mem_univ j))

@[simp] theorem coordinateNormSq_smul (a : ℂ) (z : V → ℂ) :
    coordinateNormSq (a • z) = Complex.normSq a * coordinateNormSq z := by
  simp only [coordinateNormSq, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Finset.mul_sum]

/-- The Hermitian matrix of the orthogonal projection onto the span of a nonzero vector. -/
def normalizedOuterProduct (z : V → ℂ) : Matrix V V ℂ :=
  fun i j => z i * star (z j) / (coordinateNormSq z : ℂ)

/-- Polynomial equations for a trace-one Hermitian matrix whose two-by-two minors vanish. -/
structure IsRankOneProjection (P : Matrix V V ℂ) : Prop where
  hermitian : ∀ i j, star (P i j) = P j i
  trace : (∑ i, P i i) = 1
  minor : ∀ i j k l, P i k * P j l = P i l * P j k

/-- The normalized outer product is independent of the nonzero scalar representative. -/
theorem normalizedOuterProduct_smul {z : V → ℂ} (hz : z ≠ 0) {a : ℂ} (ha : a ≠ 0) :
    normalizedOuterProduct (a • z) = normalizedOuterProduct z := by
  have hz' : (coordinateNormSq z : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (coordinateNormSq_pos hz).ne'
  have ha' : (Complex.normSq a : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr ha).ne'
  apply Matrix.ext
  intro i j
  simp only [normalizedOuterProduct, Pi.smul_apply, smul_eq_mul, star_mul,
    coordinateNormSq_smul, Complex.ofReal_mul]
  rw [← Complex.mul_conj, ← Complex.star_def]
  have ha'' : star a ≠ 0 := star_ne_zero.mpr ha
  field_simp [ha, ha'', hz'] <;> ring

/-- The normalized outer product of a nonzero vector satisfies the projection equations. -/
theorem isRankOneProjection_normalizedOuterProduct {z : V → ℂ} (hz : z ≠ 0) :
    IsRankOneProjection (normalizedOuterProduct z) := by
  have hden : (coordinateNormSq z : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (coordinateNormSq_pos hz).ne'
  constructor
  · intro i j
    simp only [normalizedOuterProduct, star_div₀, star_mul, star_star]
    rw [show star (coordinateNormSq z : ℂ) = (coordinateNormSq z : ℂ) by simp]
  · change (∑ i, z i * star (z i) / (coordinateNormSq z : ℂ)) = 1
    simp only [Complex.star_def, Complex.mul_conj, ← Finset.sum_div, ← Complex.ofReal_sum]
    exact div_self hden
  · intro i j k l
    simp only [normalizedOuterProduct, div_eq_mul_inv]
    ring

/-- A column with nonzero diagonal entry reconstructs the whole projection matrix. -/
theorem IsRankOneProjection.eq_normalizedOuterProduct_column {P : Matrix V V ℂ}
    (hP : IsRankOneProjection P) (j : V) (hj : P j j ≠ 0) :
    normalizedOuterProduct (fun i => P i j) = P := by
  have hrel (i k : V) : P i k * P j j = P i j * star (P k j) := by
    rw [hP.hermitian]
    exact hP.minor i j k j
  have hden : (coordinateNormSq (fun i => P i j) : ℂ) = P j j := by
    calc
      _ = ∑ i, (Complex.normSq (P i j) : ℂ) := by simp only [coordinateNormSq, Complex.ofReal_sum]
      _ = ∑ i, P i i * P j j := Finset.sum_congr rfl fun i _ => by
        simpa only [Complex.star_def, Complex.mul_conj] using (hrel i i).symm
      _ = P j j := by rw [← Finset.sum_mul, hP.trace, one_mul]
  apply Matrix.ext
  intro i k
  change P i j * star (P k j) / (coordinateNormSq (fun v => P v j) : ℂ) = P i k
  rw [hden]
  exact (div_eq_iff hj).mpr (hrel i k).symm

/-- Every solution of the projection equations comes from a nonzero vector. -/
theorem IsRankOneProjection.exists_normalizedOuterProduct {P : Matrix V V ℂ}
    (hP : IsRankOneProjection P) : ∃ z : V → ℂ, z ≠ 0 ∧ normalizedOuterProduct z = P := by
  obtain ⟨j, hj⟩ : ∃ j, P j j ≠ 0 := by
    by_contra! h
    simpa only [h, Finset.sum_const_zero, zero_ne_one] using hP.trace
  refine ⟨fun i => P i j, ?_, hP.eq_normalizedOuterProduct_column j hj⟩
  exact fun e => hj (congrFun e j)

/-- Equality of projection matrices identifies nonzero vectors up to rescaling. -/
theorem exists_smul_of_normalizedOuterProduct_eq {z w : V → ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (h : normalizedOuterProduct z = normalizedOuterProduct w) :
    ∃ a : ℂ, a ≠ 0 ∧ w = a • z := by
  obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
    by_contra! hzero
    exact hz (funext hzero)
  have hz' : (coordinateNormSq z : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (coordinateNormSq_pos hz).ne'
  have hw' : (coordinateNormSq w : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (coordinateNormSq_pos hw).ne'
  have hPz : normalizedOuterProduct z j j ≠ 0 := div_ne_zero
    (mul_ne_zero hj (star_ne_zero.mpr hj)) hz'
  have hwj : w j ≠ 0 := by
    rw [h] at hPz
    intro hzero
    exact hPz (by simp [normalizedOuterProduct, hzero])
  let a := star (z j) / (coordinateNormSq z : ℂ)
  let b := star (w j) / (coordinateNormSq w : ℂ)
  have ha : a ≠ 0 := div_ne_zero (star_ne_zero.mpr hj) hz'
  have hb : b ≠ 0 := div_ne_zero (star_ne_zero.mpr hwj) hw'
  refine ⟨a / b, div_ne_zero ha hb, ?_⟩
  funext i
  change w i = a / b * z i
  have h' : z i * a = w i * b := by
    change z i * (star (z j) / _) = w i * (star (w j) / _)
    rw [← mul_div_assoc, ← mul_div_assoc]
    exact congrFun (congrFun h i) j
  rw [div_mul_eq_mul_div]
  exact (eq_div_iff hb).mpr (h'.symm.trans (mul_comm _ _))

/-- The normalized outer product is continuous on the nonzero vectors. -/
theorem continuous_normalizedOuterProduct :
    Continuous (fun z : {z : V → ℂ // z ≠ 0} => normalizedOuterProduct z.1) := by
  have hcoord (i : V) : Continuous (fun z : {z : V → ℂ // z ≠ 0} => z.1 i) :=
    (continuous_apply i).comp continuous_subtype_val
  have hm : Continuous (fun z : {z : V → ℂ // z ≠ 0} => coordinateNormSq z.1) :=
    continuous_finsetSum _ (fun i _ => Complex.continuous_normSq.comp (hcoord i))
  apply continuous_matrix
  intro i j
  exact ((hcoord i).mul (Complex.continuous_conj.comp (hcoord j))).div
    (Complex.continuous_ofReal.comp hm)
    (fun z => Complex.ofReal_ne_zero.mpr (coordinateNormSq_pos z.2).ne')

end Langlands.AlgebraicGeometry.PointTopology
