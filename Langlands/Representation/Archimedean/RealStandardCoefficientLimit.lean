import Langlands.Representation.Archimedean.RealParabolicLimitValue
import Langlands.Representation.Archimedean.RealLeviPairing
import Langlands.Representation.Archimedean.RealLeviParabolicIntegration
import Langlands.Representation.Archimedean.RealLeviChartIntegrable
import Langlands.Representation.Archimedean.RealJacquetMatrixCoefficient

/-! # The normalized real standard matrix coefficient limit -/

noncomputable section

open MeasureTheory Matrix Filter Topology Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
open scoped ENNReal

namespace Langlands.Archimedean

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open RealInducedStandardBound RealLeviChart RealLeviLimit RealLeviPairing RealLeviTorus
  RealParabolicLimitValue RealPrincipalSeriesDuality RealJacquetCoefficient
  RealStrictCharacterLanglandsQuotient PartialJacquet GramFormula

/-- The scalar by which the inverse series transforms under a positive Levi scaling. -/
def realStandardScaleCharacter {c : ℕ} (sz : Fin c → ℕ) (ds : List RealBlock)
    {s : ℝ} (hs : 0 < s) : ℂ :=
  principalSeriesCharacter ℝ (∑ j, sz j) (dualChar (realPositionCharacter ds))
    (fun p => Units.mk0 (scaleVec sz s p) (scaleVec_pos sz hs p).ne')

/-- The modulus of the scalar for the inverse principal series, before combining
positions within the same Levi block. -/
theorem norm_realStandardScaleCharacter {c : ℕ} (sz : Fin c → ℕ) (ds : List RealBlock)
    {s : ℝ} (hs : 0 < s) :
    ‖realStandardScaleCharacter sz ds hs‖ =
      s ^ (∑ p : Fin (∑ j, sz j), (cls sz p : ℝ) *
        (-(realPositionExponent ds p).re + (((∑ j, sz j : ℕ) : ℝ) - 1) / 2 - (p : ℕ))) := by
  rw [realStandardScaleCharacter, norm_principalSeriesCharacter (isSignedPower ds).dual,
    Real.rpow_sum_of_pos hs]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [Units.val_mk0, abs_of_pos (scaleVec_pos sz hs p), scaleVec, ← Real.rpow_natCast,
    ← Real.rpow_mul hs.le, Complex.neg_re]

private theorem torusMeasure_real_univ_pos (r : ℕ) :
    0 < (torusMeasure r).real Set.univ := by
  rw [measureReal_def, ENNReal.toReal_pos_iff]
  have hvol : 0 < volume (Set.Ioc (0 : ℝ) (2 * Real.pi)) := by
    rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_pos]
    positivity
  constructor
  · rw [torusMeasure, Measure.pi_univ]
    refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ => ?_)
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact hvol.ne'
  · exact measure_lt_top _ _

/-- For fixed Levi sizes and admissible ordered exponents, the norm of a standard
matrix coefficient divided by the modulus of the inverse scalar tends to a positive
constant times the norm of the torus-averaged Levi pairing. -/
def RealStandardCoefficientLimitStatement : Prop :=
  ∀ (c : ℕ) (sz : Fin c → ℕ) (ds : List RealBlock), Admissible sz ds →
    ∃ A : ℝ, 0 < A ∧
      ∀ (u h : Langlands.GeneralLinear (∑ j, sz j) ℝ → ℂ),
        u ∈ kFiniteFunctions (principalSeries ℝ (∑ j, sz j) (dualChar (realPositionCharacter ds)))
          (unitaryCompact ℝ (∑ j, sz j)) →
        h ∈ kFiniteFunctions (realStandardModule (∑ j, sz j) ds) (unitaryCompact ℝ (∑ j, sz j)) →
        Tendsto (fun k : ℕ =>
          let hs : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          ‖mc u h (scaleGL sz hs)‖ / ‖realStandardScaleCharacter sz ds hs‖) atTop
          (𝓝 (A * ‖theta (sz := sz) (slots ds (∑ j, sz j)) u h‖))

theorem realStandardCoefficientLimit : RealStandardCoefficientLimitStatement := by
  intro c sz ds hds
  obtain ⟨C, hC, hscale⟩ := exists_integral_torus_scale_eq
    realLeviChartIntegrable realLeviParabolicIntegration c sz
  let L := slots ds (∑ j, sz j)
  let a := (torusMeasure L.length).real Set.univ
  have ha : 0 < a := torusMeasure_real_univ_pos L.length
  refine ⟨C / a, div_pos hC ha, ?_⟩
  intro u h hu hh
  have ht := (tendsto_integral_scale realLeviChartIntegrable hds.rank hds.anti hds.strict hu hh).norm
  have ht' := ht.const_mul (C / a)
  change Tendsto _ _ (𝓝 ((C / a) * ‖theta (sz := sz) L u h‖)) at ht'
  refine ht'.congr fun k => ?_
  have hs : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hL := slots_cls_eq (sz := sz) hds.strict
  rw [hscale (isSignedPower ds) hu.1 hh.1.1 L hL hs, norm_mul, norm_inv, norm_smul, norm_mul,
    norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hC.le]
  change C / a * (‖realStandardScaleCharacter sz ds hs‖⁻¹ *
    (a * (C⁻¹ * ‖mc u h (scaleGL sz hs)‖))) = _
  field_simp [ha.ne', hC.ne']

end Langlands.Archimedean
