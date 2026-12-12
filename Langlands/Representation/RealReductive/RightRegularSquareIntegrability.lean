import Langlands.Representation.Archimedean.UnitaryHilbertSquareIntegrability
import Langlands.Representation.RealReductive.Representation
import Langlands.Representation.Unitary.CompactIsotypicCompleteness
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Square integrability of irreducible constituents of right translation -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace

universe v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [SFinite μ]

private theorem lintegral_enorm_sq_setIntegral_mul_right_lt_top [μ.IsMulLeftInvariant] (F : Lp ℂ 2 μ)
    {s : Set G} (hs : μ s ≠ ∞) :
    (∫⁻ g, ‖∫ x in s, F (x * g) ∂μ‖ₑ ^ (2 : ℝ) ∂μ) < ∞ := by
  have hF := Lp.stronglyMeasurable F
  have h2₀ : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hpoint (g : G) :
      ‖∫ x in s, F (x * g) ∂μ‖ₑ ^ (2 : ℝ) ≤
        μ s * ∫⁻ x in s, ‖F (x * g)‖ₑ ^ (2 : ℝ) ∂μ := by
    have hf : AEStronglyMeasurable (fun x => F (x * g)) (μ.restrict s) :=
      (hF.comp_measurable (measurable_mul_const g)).aestronglyMeasurable
    have hnorm := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1 : ℝ≥0∞) ≤ 2) hf
    rw [eLpNorm_one_eq_lintegral_enorm hf, eLpNorm_eq_lintegral_rpow_enorm_toReal h2₀ h2top hf,
      Measure.restrict_apply_univ] at hnorm
    norm_num at hnorm
    have hupper := (enorm_integral_le_lintegral_enorm (μ := μ.restrict s)
      (fun x => F (x * g))).trans hnorm
    calc
      _ ≤ ((∫⁻ x in s, ‖F (x * g)‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
          μ s ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow (by simpa only [ENNReal.rpow_two] using hupper) (by norm_num)
      _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        norm_num [mul_comm]
  have hmeas : Measurable (Function.uncurry fun g x : G => ‖F (x * g)‖ₑ ^ (2 : ℝ)) :=
    (hF.measurable.comp (measurable_snd.mul measurable_fst)).enorm.pow_const _
  have hfinite : (∫⁻ z, ‖F z‖ₑ ^ (2 : ℝ) ∂μ) < ∞ := by
    simpa using (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top h2₀ h2top
      (Lp.aestronglyMeasurable F)).mp (Lp.eLpNorm_lt_top F)
  refine (lintegral_mono hpoint).trans_lt ?_
  rw [lintegral_const_mul' _ _ hs, lintegral_lintegral_swap hmeas.aemeasurable]
  simp_rw [lintegral_mul_left_eq_self (fun z => ‖F z‖ₑ ^ (2 : ℝ)), lintegral_const,
    Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top hs.lt_top (ENNReal.mul_lt_top hfinite hs.lt_top)

variable [μ.IsMulRightInvariant]

/-- Every Hilbert matrix coefficient of an irreducible unitary representation
with a nonzero bounded intertwiner into the right regular representation
on `L²` is square-integrable. -/
def RightRegularSquareIntegrabilityStatement : Prop :=
  have := ‹SFinite μ›;
  have := ‹SecondCountableTopology G›;
  ∀ [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    (π : HilbertRepresentation.{v, w} G) (T : π.Space →L[ℂ] Lp ℂ 2 μ),
    π.IsIrreducible → π.IsUnitary → T ≠ 0 →
    (∀ g x, T (π.action g x) = Langlands.Analysis.compactRightRegular μ g (T x)) →
    ∀ x y, MemLp (fun g => ⟪x, π.action g y⟫_ℂ) 2 μ

theorem rightRegularSquareIntegrability :
    RightRegularSquareIntegrabilityStatement.{v, w} μ := by
  intro _ _ π T hirr hunit hT hint
  obtain ⟨y, hyT⟩ : ∃ y, T y ≠ 0 := by
    by_contra! h
    exact hT (ContinuousLinearMap.ext h)
  have hy : y ≠ 0 := fun h => hyT (h ▸ map_zero T)
  obtain ⟨s, hs, hsfin, hsint⟩ :
      ∃ s : Set G, MeasurableSet s ∧ μ s < ∞ ∧ ∫ x in s, T y x ∂μ ≠ 0 := by
    by_contra! h
    apply hyT
    apply Lp.ext
    refine (Lp.ae_eq_zero_of_forall_setIntegral_eq_zero (T y) (by norm_num) (by norm_num)
      (fun s _ hs => integrableOn_Lp_of_measure_ne_top _ (by norm_num) hs.ne) h).trans ?_
    exact (Lp.coeFn_zero ℂ 2 μ).symm
  let c : Lp ℂ 2 μ := indicatorConstLp 2 hs hsfin.ne 1
  let x := T.adjoint c
  have hxy (g : G) : ⟪x, π.action g y⟫_ℂ = ∫ z in s, T y (z * g) ∂μ := by
    rw [ContinuousLinearMap.adjoint_inner_left, hint, L2.inner_indicatorConstLp_one hs hsfin.ne]
    apply integral_congr_ae
    exact ae_restrict_of_ae (Lp.coeFn_compMeasurePreserving (T y) (measurePreserving_mul_right μ g))
  have hx : x ≠ 0 := by
    intro h
    have he := hxy 1
    simp only [h, inner_zero_left, mul_one] at he
    exact hsint he.symm
  have hm : AEStronglyMeasurable (fun g => ⟪x, π.action g y⟫_ℂ) μ :=
    (continuous_const.inner (π.continuous_action.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
  have hxyLp : MemLp (fun g => ⟪x, π.action g y⟫_ℂ) 2 μ := by
    apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (p := 2) (by norm_num) (by norm_num) hm).mpr
    simpa only [hxy, ENNReal.toReal_ofNat] using lintegral_enorm_sq_setIntegral_mul_right_lt_top μ (T y) hsfin.ne
  exact Langlands.Archimedean.memLp_two_coefficients_of_one π.action μ π.continuous_action
    hunit hirr hx hy hxyLp

end Langlands.RealReductive
