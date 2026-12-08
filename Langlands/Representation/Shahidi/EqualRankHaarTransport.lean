import Langlands.Representation.Shahidi.MeasureTransport
import Langlands.Representation.RankinSelberg.RankOneMatrixFunctionalEquationComparisonGLDensity
import Mathlib.Topology.Algebra.IsOpenUnits

/-! # The multiplicative and additive measures in matrix coordinates

The inverse densities on the unit group and on the general linear group
cancel the densities in Shahidi (1984), pp. 76–77. -/

noncomputable section

open MeasureTheory Measure
open scoped NNReal ENNReal

namespace Langlands.Shahidi

open HarmonicAnalysis RankinSelberg RankinSelberg.GLDeterminantDensity

universe uF

section Units

variable {F : Type uF} [Field F] [TopologicalSpace F] [IsTopologicalDivisionRing F] [T2Space F]
  [MeasurableSpace F] [BorelSpace F] [MeasurableSpace Fˣ] [BorelSpace Fˣ]

/-- Inverse absolute-value density on the nonzero elements, pulled back along
the inclusion of the field's units. -/
def unitsMeasureFromField (χ : F →*₀ ℝ≥0) (μ : Measure F) : Measure Fˣ :=
  (μ.comap Units.val).withDensity (fun z : Fˣ => (↑((χ (z : F))⁻¹) : ℝ≥0∞))

private theorem unitsRestriction_map_left (μ : Measure F) (z : Fˣ) (c : ℝ≥0)
    (hscale : μ.map (fun x => (z : F) * x) = c • μ) :
    (μ.comap Units.val).map (fun a : Fˣ => z * a) = c • μ.comap Units.val := by
  have he := (IsOpenUnits.isOpenEmbedding_unitsVal (M := F)).measurableEmbedding
  have hM : Measurable (fun x : F => (z : F) * x) :=
    (continuous_const.mul continuous_id).measurable
  ext S hS
  rw [Measure.map_apply (measurable_const_mul z) hS, he.comap_apply, Measure.smul_apply,
    he.comap_apply, ← Measure.smul_apply, ← hscale,
    Measure.map_apply hM (he.measurableSet_image' hS)]
  congr 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨z * y, hy, rfl⟩
  · rintro ⟨y, hy, hxy⟩
    refine ⟨z⁻¹ * y, ?_, ?_⟩
    · simpa only [Set.mem_preimage, ← mul_assoc, mul_inv_cancel, one_mul] using hy
    · rw [Units.val_mul, Units.val_inv_eq_inv_val, hxy, inv_mul_cancel_left₀ z.ne_zero]

omit [IsTopologicalDivisionRing F] [T2Space F] [MeasurableSpace F] [BorelSpace F] in
private theorem unitsWeight_measurable (χ : F →*₀ ℝ≥0) (hχ : Continuous χ) :
    Measurable (fun z : Fˣ => (↑((χ (z : F))⁻¹) : ℝ≥0∞)) := by
  have h : Continuous (fun z : Fˣ => (χ (z : F))⁻¹) :=
    (hχ.comp Units.continuous_val).inv₀ (fun z => (map_ne_zero χ).mpr z.ne_zero)
  exact h.measurable.coe_nnreal_ennreal

/-- The inverse absolute-value density turns additive Haar measure into Haar
measure on the field's units. -/
theorem unitsMeasureFromField_isHaar (χ : F →*₀ ℝ≥0) (hχ : Continuous χ)
    (μ : Measure F) [μ.IsAddHaarMeasure] [LocallyCompactSpace Fˣ]
    (hscale : ∀ z : Fˣ, μ.map (fun x => (z : F) * x) = (χ (z : F))⁻¹ • μ) :
    (unitsMeasureFromField χ μ).IsHaarMeasure := by
  let m := μ.comap (Units.val : Fˣ → F)
  let w : Fˣ → ℝ≥0 := fun z => (χ (z : F))⁻¹
  have hw : Measurable (fun z => (w z : ℝ≥0∞)) := unitsWeight_measurable χ hχ
  have hw₀ (z : Fˣ) : w z ≠ 0 := inv_ne_zero ((map_ne_zero χ).mpr z.ne_zero)
  have hwm (g z : Fˣ) : w (g⁻¹ * z) = (w g)⁻¹ * w z := by
    dsimp [w]
    rw [Units.val_inv_eq_inv_val, map_mul, map_inv₀, mul_inv]
  have hleft : IsMulLeftInvariant (unitsMeasureFromField χ μ) := by
    constructor
    intro g
    change (m.withDensity (fun z => (w z : ℝ≥0∞))).map (MeasurableEquiv.mulLeft g) = _
    rw [map_withDensity_equiv]
    change (m.map (fun a => g * a)).withDensity (fun a => (w (g⁻¹ * a) : ℝ≥0∞)) =
      m.withDensity (fun a => (w a : ℝ≥0∞))
    rw [show m.map (fun a => g * a) = w g • m from unitsRestriction_map_left μ g _ (hscale g)]
    rw [← Measure.coe_nnreal_smul, withDensity_smul_measure]
    simp only [hwm, ENNReal.coe_mul, ENNReal.coe_inv (hw₀ g)]
    rw [show (fun a : Fˣ => (w g : ℝ≥0∞)⁻¹ * (w a : ℝ≥0∞)) =
        (w g : ℝ≥0∞)⁻¹ • (fun a => (w a : ℝ≥0∞)) by rfl, withDensity_smul _ hw, smul_smul,
      ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.mpr (hw₀ g)) ENNReal.coe_ne_top, one_smul]
  have he := IsOpenUnits.isOpenEmbedding_unitsVal (M := F)
  let : IsFiniteMeasureOnCompacts m :=
    IsFiniteMeasureOnCompacts.comap' μ he.continuous he.measurableEmbedding
  let : IsOpenPosMeasure m := IsOpenPosMeasure.comap μ he
  let : IsLocallyFiniteMeasure (unitsMeasureFromField χ μ) :=
    IsLocallyFiniteMeasure.withDensity_coe
      ((hχ.comp Units.continuous_val).inv₀ (fun z => (map_ne_zero χ).mpr z.ne_zero))
  refine { lt_top_of_isCompact := fun _ h => h.measure_lt_top, open_pos := ?_ }
  intro S hS hS₀ hzero
  change m.withDensity (fun z => (w z : ℝ≥0∞)) S = 0 at hzero
  have hz := (withDensity_apply_eq_zero (s := S) hw).mp hzero
  have hs : {z | (w z : ℝ≥0∞) ≠ 0} = Set.univ :=
    Set.eq_univ_of_forall (fun z => ENNReal.coe_ne_zero.mpr (hw₀ z))
  rw [hs, Set.univ_inter] at hz
  exact hS.measure_ne_zero m hS₀ hz

/-- Multiplying back by the absolute value recovers the additive measure
whenever the origin has measure zero. -/
theorem fieldMeasureFromUnits_unitsMeasureFromField
    (χ : F →*₀ ℝ≥0) (hχ : Continuous χ) (abv : AbsoluteValue F ℝ)
    (habv : ∀ x, abv x = χ x) (μ : Measure F) (hμ : μ {0} = 0) :
    fieldMeasureFromUnits abv (unitsMeasureFromField χ μ) = μ := by
  have he := (IsOpenUnits.isOpenEmbedding_unitsVal (M := F)).measurableEmbedding
  have hw₀ (z : Fˣ) : χ (z : F) ≠ 0 := (map_ne_zero χ).mpr z.ne_zero
  have hcancel (z : Fˣ) :
      ENNReal.ofReal (abv (z : F)) = (↑((χ (z : F))⁻¹) : ℝ≥0∞)⁻¹ := by
    rw [habv, ENNReal.ofReal_coe_nnreal, ENNReal.coe_inv (hw₀ z), inv_inv]
  have hrange : Set.range (Units.val : Fˣ → F) = {0}ᶜ := by
    ext x
    exact isUnit_iff_ne_zero
  unfold fieldMeasureFromUnits unitsMeasureFromField
  simp_rw [hcancel]
  rw [withDensity_inv_same (unitsWeight_measurable χ hχ) (Filter.Eventually.of_forall
    (fun z => ENNReal.coe_ne_zero.mpr (inv_ne_zero (hw₀ z))))
    (Filter.Eventually.of_forall (fun _ => ENNReal.coe_ne_top)), he.map_comap, hrange]
  apply Measure.restrict_eq_self_of_ae_mem
  simpa [ae_iff] using hμ

end Units

section Matrix

variable {F : Type uF} [Field F] [TopologicalSpace F] [IsTopologicalDivisionRing F] [T2Space F]
  [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] {r : ℕ}
  [MeasurableSpace (Langlands.GeneralLinear r F)] [BorelSpace (Langlands.GeneralLinear r F)]

private instance matrixBorel : BorelSpace (Matrix (Fin r) (Fin r) F) :=
  inferInstanceAs (BorelSpace (Fin r → Fin r → F))

/-- The forward determinant density recovers the restriction of the original
matrix measure to the invertible locus. -/
theorem matrixMeasureFromGeneralLinear_weightedRestriction
    (χ : F →*₀ ℝ≥0) (hχ : Continuous χ) (abv : AbsoluteValue F ℝ)
    (habv : ∀ x, abv x = χ x) (μ : Measure (Matrix (Fin r) (Fin r) F)) :
    matrixMeasureFromGeneralLinear r abv (weightedRestriction r χ μ) =
      μ.restrict (Set.range (Units.val : Langlands.GeneralLinear r F →
        Matrix (Fin r) (Fin r) F)) := by
  have hw : Measurable (fun g : Langlands.GeneralLinear r F => (weight r χ g : ℝ≥0∞)) :=
    (continuous_weight r χ hχ).measurable.coe_nnreal_ennreal
  have hcancel (g : Langlands.GeneralLinear r F) :
      ENNReal.ofReal (abv g.val.det) ^ r = (weight r χ g : ℝ≥0∞)⁻¹ := by
    rw [habv, ENNReal.ofReal_coe_nnreal, ← ENNReal.coe_pow,
      ← ENNReal.coe_inv (weight_ne_zero r χ g), weight_eq, inv_pow, inv_inv]
  unfold matrixMeasureFromGeneralLinear weightedRestriction
  simp_rw [hcancel]
  rw [withDensity_inv_same hw (Filter.Eventually.of_forall
    (fun g => ENNReal.coe_ne_zero.mpr (weight_ne_zero r χ g)))
    (Filter.Eventually.of_forall (fun _ => ENNReal.coe_ne_top)), additiveRestriction,
    (isOpenEmbedding_generalLinear_val (K := F) r).measurableEmbedding.map_comap]

end Matrix

end Langlands.Shahidi
