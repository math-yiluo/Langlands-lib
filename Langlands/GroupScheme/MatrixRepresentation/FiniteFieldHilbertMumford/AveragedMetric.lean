import Langlands.GroupScheme.MatrixRepresentation.FiniteFieldHilbertMumford.WeightMetric

/-! # Rational coordinate rows for a finite sum of squares -/

noncomputable section

namespace Langlands.Analysis

variable {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J]

/-- Coordinate rows of a finite family of integral endomorphisms. The row at
the distinguished index is zero because `weightMetricVector` already includes
the original coordinates. -/
def averagedMetricRows (A : J → (ι → ℤ) →ₗ[ℤ] (ι → ℤ)) (e : J) :
    J × ι → ι → ℚ :=
  fun (j, i) l => if j = e then 0 else (A j (Pi.single l 1) i : ℚ)

omit [Fintype J] in
private theorem rationalWeight_averagedMetricRows
    (A : J → (ι → ℤ) →ₗ[ℤ] (ι → ℤ)) (e j : J) (i : ι) (x : ι → ℤ) :
    rationalWeight (averagedMetricRows A e (j, i))
        (realWeightCoordinates fun l => (x l : ℚ)) =
      if j = e then 0 else (A j x i : ℝ) := by
  by_cases hj : j = e
  · simp [rationalWeight_apply, averagedMetricRows, hj]
  · have hx : (∑ l : ι, x l • Pi.single l (1 : ℤ)) = x := by
      ext l
      simp [Pi.single_apply]
    rw [ite_eq_right hj]
    conv_rhs => rw [← hx]
    simp only [rationalWeight_apply, averagedMetricRows, ite_eq_right hj, realWeightCoordinates_apply,
      Rat.cast_intCast, Finset.sum_apply, map_sum, map_smul, Pi.smul_apply, smul_eq_mul,
      Int.cast_sum, Int.cast_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The norm from the rational rows is the sum of the squared coordinate
norms of the images, including the identity image at the distinguished index. -/
theorem norm_sq_weightMetricVector_averagedMetricRows
    (A : J → (ι → ℤ) →ₗ[ℤ] (ι → ℤ)) (e : J) (he : A e = LinearMap.id) (x : ι → ℤ) :
    ‖weightMetricVector (averagedMetricRows A e) (realWeightCoordinates fun i => (x i : ℚ))‖ ^ 2 =
      ∑ j : J, ∑ i : ι, (A j x i : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Real.norm_eq_abs, sq_abs]
  change (∑ i : ι, ((x i : ℚ) : ℝ) ^ 2) +
    (∑ j : J, ∑ i : ι, rationalWeight (averagedMetricRows A e (j, i))
      (realWeightCoordinates fun l => (x l : ℚ)) ^ 2) = _
  simp only [Rat.cast_intCast, rationalWeight_averagedMetricRows]
  let s (j : J) := ∑ i : ι, (A j x i : ℝ) ^ 2
  have h (j : J) :
      (∑ i : ι, (if j = e then 0 else (A j x i : ℝ)) ^ 2) =
        if j = e then 0 else s j := by
    by_cases hj : j = e <;> simp [hj, s]
  simp only [h]
  change (∑ i : ι, (x i : ℝ) ^ 2) + (∑ j : J, if j = e then 0 else s j) = ∑ j : J, s j
  have hidentity : (∑ i : ι, (x i : ℝ) ^ 2) = s e := by simp [s, he]
  have hsingle : (∑ j : J, if j = e then s j else 0) = s e := by simp
  rw [hidentity, ← hsingle, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by by_cases hj : j = e <;> simp [hj]

end Langlands.Analysis
