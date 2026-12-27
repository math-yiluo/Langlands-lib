import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRootMeasures

/-! # Determinant comparison of normalizations in real coordinates -/

noncomputable section
set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Module
open scoped NNReal ENNReal

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

namespace CoordinateHaar

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The inverse absolute Jacobian of `l`, with the source and target volumes specified by
bases. The equivalence `j` orders the target basis by source indices. -/
def factor (A : Basis ι ℝ E) (D : Basis κ ℝ F) (l : E ≃L[ℝ] F) (j : ι ≃ κ) : ℝ≥0∞ :=
  ENNReal.ofReal |(LinearMap.det ((D.equiv (A.map l.toLinearEquiv) j.symm).toLinearMap))⁻¹|

variable [BorelSpace E] [BorelSpace F]

/-- A scale per real coordinate, relative to the parallelepiped of `A`. -/
def measure (A : Basis ι ℝ E) (r : ℝ≥0) : Measure E :=
  r ^ finrank ℝ E • A.addHaar

theorem isAddHaarMeasure (A : Basis ι ℝ E) {r : ℝ≥0} (hr : r ≠ 0) :
    IsAddHaarMeasure (measure A r) :=
  IsAddHaarMeasure.nnreal_smul _ (pow_ne_zero _ hr)

theorem map_addHaar (A : Basis ι ℝ E) (D : Basis κ ℝ F) (l : E ≃L[ℝ] F) (j : ι ≃ κ) :
    A.addHaar.map l = factor A D l j • D.addHaar := by
  let e := D.equiv (A.map l.toLinearEquiv) j.symm
  have : FiniteDimensional ℝ F := D.finiteDimensional_of_finite
  have hne : LinearMap.det e.toLinearMap ≠ 0 := LinearEquiv.coe_det e ▸ (LinearEquiv.det e).ne_zero
  have he : D.map e = (A.map l.toLinearEquiv).reindex j := by
    ext i
    rw [Basis.map_apply, Basis.reindex_apply, Basis.equiv_apply]
  have hm : D.addHaar.map e.toLinearMap = (D.map e).addHaar :=
    D.map_addHaar e.toContinuousLinearEquiv
  rw [Basis.map_addHaar, ← Basis.addHaar_reindex (A.map l.toLinearEquiv) j, ← he, ← hm]
  exact map_linearMap_addHaar_eq_smul_addHaar D.addHaar hne

theorem map_measure (A : Basis ι ℝ E) (D : Basis κ ℝ F) (l : E ≃L[ℝ] F) (j : ι ≃ κ)
    (r : ℝ≥0) : (measure A r).map l = factor A D l j • measure D r := by
  rw [measure, Measure.map_smul _ l.continuous.measurable.aemeasurable, map_addHaar A D l j,
    l.toLinearEquiv.finrank_eq, measure, smul_comm]

omit [MeasurableSpace E] [MeasurableSpace F] [BorelSpace E] [BorelSpace F] [Fintype ι] in
/-- For a permutation and independent rescaling of the coordinates, the factor is the inverse
product of the absolute scales. In particular independent sign changes cost no volume. -/
theorem factor_of_units (A : Basis ι ℝ E) (D : Basis κ ℝ F) (l : E ≃L[ℝ] F) (j : ι ≃ κ)
    (s : κ → ℝˣ) (h : ∀ k, l (A (j.symm k)) = (s k : ℝ) • D k) :
    factor A D l j = ENNReal.ofReal ((∏ k, |(s k : ℝ)|)⁻¹) := by
  classical
  let B := (A.map l.toLinearEquiv).reindex j
  have hb : B = D.unitsSMul s := by
    ext k
    simp only [B, Basis.reindex_apply, Basis.map_apply, Basis.unitsSMul_apply, Units.smul_def]
    exact h k
  have he : D.equiv (A.map l.toLinearEquiv) j.symm = D.equiv B (Equiv.refl κ) := by
    apply LinearEquiv.toLinearMap_injective
    apply D.ext
    intro k
    simp only [LinearEquiv.coe_coe, Basis.equiv_apply, Equiv.refl_apply, B, Basis.reindex_apply]
  rw [factor, he, Basis.det_basis, hb, Basis.det_unitsSMul_self, abs_inv, Finset.abs_prod]

theorem prod [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (A : Basis ι ℝ E) (D : Basis κ ℝ F) (r : ℝ≥0) :
    (measure A r).prod (measure D r) = measure (A.prod D) r := by
  rw [measure, measure, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, ← pow_add,
    ← Basis.prod_addHaar, ← Module.finrank_prod, measure]

theorem eq_map (A : Basis ι ℝ E) (r : ℝ≥0) :
    measure A r = (r ^ finrank ℝ E • (volume : Measure (ι → ℝ))).map A.equivFun.symm := by
  have : FiniteDimensional ℝ E := A.finiteDimensional_of_finite
  have hm : Measurable A.equivFun.symm := A.equivFunL.symm.continuous.measurable
  rw [Measure.map_smul _ hm.aemeasurable, measure, RootBases.addHaar_eq_map]

end CoordinateHaar

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
