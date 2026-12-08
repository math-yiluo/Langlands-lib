import Langlands.Representation.Shahidi.CoordinateMeasures

/-! # Choosing the equal-rank coordinate factors

In the geometric measure normalization of Shahidi (1984), pp. 75–77, the
first column of the matrix uses the chosen row measure. At rank at least two,
scalar normalizations of the individual row and matrix factors allow the
whole row measure, the mass of its tail box, and the whole matrix measure
to be prescribed. -/

noncomputable section

open MeasureTheory
open scoped NNReal ENNReal

namespace Langlands.Shahidi

open HarmonicAnalysis

universe uF

section Product

variable {F : Type uF} [AddGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [MeasurableSpace F] [BorelSpace F]

/-- Scaling finitely many entry measures scales their product by the product
of the entry scalars. -/
theorem matrixCoordinateMeasure_scale {r s : ℕ}
    (μ : Fin r → Fin s → AdditiveHaarMeasure F) [∀ i j, SigmaFinite (μ i j).measure]
    (c : Fin r → Fin s → ℝ≥0) (hc : ∀ i j, 0 < c i j) :
    matrixCoordinateMeasure (fun i j => (μ i j).scale (c i j) (hc i j)) =
      (∏ i, ∏ j, (c i j : ℝ≥0∞)) • matrixCoordinateMeasure μ := by
  let : ∀ i j, SigmaFinite ((μ i j).scale (c i j) (hc i j)).measure := fun i j => by
    change SigmaFinite (c i j • (μ i j).measure)
    infer_instance
  apply Measure.pi_eq
  intro S _
  change ((∏ i, ∏ j, (c i j : ℝ≥0∞)) •
      Measure.pi (fun i => rowCoordinateMeasure (μ i))) (Set.univ.pi S) =
    ∏ i, rowCoordinateMeasure (fun j => (μ i j).scale (c i j) (hc i j)) (S i)
  rw [Measure.smul_apply, Measure.pi_pi]
  simp_rw [rowCoordinateMeasure_scale, Measure.smul_apply, smul_eq_mul]
  exact Finset.prod_mul_distrib.symm

end Product

section Coordinates

variable {F : Type uF} [AddGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [MeasurableSpace F] [BorelSpace F] {r : ℕ}

private def firstCoordinateScale (c : ℝ≥0) : Fin (r + 1) → ℝ≥0 :=
  Fin.cases c fun _ => 1

private theorem firstCoordinateScale_pos {c : ℝ≥0} (hc : 0 < c) (i : Fin (r + 1)) :
    0 < firstCoordinateScale c i :=
  Fin.cases hc (fun _ => zero_lt_one) i

private theorem firstCoordinateScale_prod (c : ℝ≥0) :
    ∏ i : Fin (r + 1), (firstCoordinateScale c i : ℝ≥0∞) = c := by
  rw [Fin.prod_univ_succ]
  simp [firstCoordinateScale]

private def rowScalars (c : ℝ≥0) : Fin (r + 2) → ℝ≥0 :=
  Fin.cases c⁻¹ (firstCoordinateScale c)

private theorem rowScalars_pos {c : ℝ≥0} (hc : 0 < c) (i : Fin (r + 2)) :
    0 < rowScalars c i :=
  Fin.cases (inv_pos.mpr hc) (firstCoordinateScale_pos hc) i

private theorem rowScalars_prod {c : ℝ≥0} (hc : 0 < c) :
    ∏ i : Fin (r + 2), (rowScalars c i : ℝ≥0∞) = 1 := by
  rw [Fin.prod_univ_succ]
  change (↑(c⁻¹) : ℝ≥0∞) * (∏ i : Fin (r + 1), (firstCoordinateScale c i : ℝ≥0∞)) = 1
  rw [firstCoordinateScale_prod, ← ENNReal.coe_mul, inv_mul_cancel₀ hc.ne', ENNReal.coe_one]

private def matrixScalars (c d : ℝ≥0) (i : Fin (r + 2)) : Fin (r + 2) → ℝ≥0 :=
  Fin.cases (rowScalars c i) (firstCoordinateScale (if i = 0 then d else 1))

private theorem matrixScalars_pos {c d : ℝ≥0} (hc : 0 < c) (hd : 0 < d) (i j : Fin (r + 2)) :
    0 < matrixScalars c d i j :=
  Fin.cases (rowScalars_pos hc i)
    (firstCoordinateScale_pos (by split_ifs; exacts [hd, zero_lt_one])) j

private theorem matrixScalars_prod {c d : ℝ≥0} (hc : 0 < c) :
    ∏ i : Fin (r + 2), ∏ j : Fin (r + 2), (matrixScalars c d i j : ℝ≥0∞) = d := by
  have hrow (i : Fin (r + 2)) :
      ∏ j : Fin (r + 2), (matrixScalars c d i j : ℝ≥0∞) =
        (rowScalars c i : ℝ≥0∞) * ((if i = 0 then d else 1 : ℝ≥0) : ℝ≥0∞) := by
    rw [Fin.prod_univ_succ]
    change _ * (∏ j : Fin (r + 1), (firstCoordinateScale _ j : ℝ≥0∞)) = _
    rw [firstCoordinateScale_prod]
    rfl
  simp_rw [hrow, Finset.prod_mul_distrib]
  rw [rowScalars_prod hc, one_mul, Fin.prod_univ_succ]
  simp

/-- In rank `r + 2`, redistribute the row factors by `c⁻¹, c, 1, …`
and use that row in the first column. One further factor `d` off the first
column scales the full matrix measure by `d`. -/
theorem exists_equalRankCoordinateFactors (ν : AdditiveHaarMeasure F) [SigmaFinite ν.measure]
    {c d : ℝ≥0} (hc : 0 < c) (hd : 0 < d) :
    ∃ (dx : Fin (r + 2) → AdditiveHaarMeasure F)
      (da : Fin (r + 2) → Fin (r + 2) → AdditiveHaarMeasure F),
      (dx 0).measure = c⁻¹ • ν.measure ∧
      rowCoordinateMeasure dx = rowMeasure ν (r + 2) ∧
      rowCoordinateMeasure (fun i : Fin (r + 1) => dx i.succ) = c • rowMeasure ν (r + 1) ∧
      matrixCoordinateMeasure da = d • RankinSelberg.rectangularMeasure ν (r + 2) (r + 2) ∧
      ∀ i, (da i 0).measure = (dx i).measure := by
  refine ⟨fun i => ν.scale (rowScalars c i) (rowScalars_pos hc i),
    fun i j => ν.scale (matrixScalars c d i j) (matrixScalars_pos hc hd i j),
    rfl, ?_, ?_, ?_, fun _ => rfl⟩
  · rw [rowCoordinateMeasure_scale _ (rowScalars c) (rowScalars_pos hc), rowScalars_prod hc,
      one_smul, rowCoordinateMeasure_const]
  · change rowCoordinateMeasure (fun i : Fin (r + 1) =>
        ν.scale (firstCoordinateScale c i) (firstCoordinateScale_pos hc i)) = _
    rw [rowCoordinateMeasure_scale _ (firstCoordinateScale c) (firstCoordinateScale_pos hc),
      firstCoordinateScale_prod, Measure.coe_nnreal_smul, rowCoordinateMeasure_const]
  · rw [matrixCoordinateMeasure_scale _ (matrixScalars c d) (matrixScalars_pos hc hd),
      matrixScalars_prod hc, Measure.coe_nnreal_smul, matrixCoordinateMeasure_const]

end Coordinates

end Langlands.Shahidi
