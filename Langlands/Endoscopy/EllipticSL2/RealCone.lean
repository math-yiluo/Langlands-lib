import Langlands.Endoscopy.EllipticSL2.RealTestTransfer
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! # Limits of the individual elliptic sheets on real SL₂ -/

noncomputable section
open scoped MatrixGroups QuadraticAlgebra ContDiff Topology
open MeasureTheory Filter
set_option autoImplicit false

namespace Langlands.Endoscopy.EllipticSL2.RealSheets
variable {d : ℝ} {f : (ℝ × ℝ) × (ℝ × ℝ) → ℂ}

private theorem norm_le_height (hd : d ≤ 0) (z y : ℝ × ℝ) :
    ‖y‖ ≤ √(radicand d (z,y)) := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  have h := mul_nonpos_of_nonpos_of_nonneg hd (sq_nonneg z.2)
  apply max_le <;> apply Real.abs_le_sqrt <;> unfold radicand <;> dsimp <;>
    linarith [sq_nonneg y.1, sq_nonneg y.2]

private theorem sheet_measurable (hf : Continuous f) (d ε : ℝ) (z : ℝ × ℝ) :
    AEStronglyMeasurable (sheet d ε f z) volume := by
  have hr : Continuous (fun y => √(radicand d (z,y))) := by unfold radicand; fun_prop
  exact (hr.measurable.inv.smul
    (hf.comp ((continuous_const.prodMk (continuous_const.mul hr)).prodMk continuous_id)).measurable
    ).aestronglyMeasurable

private theorem sheet_bound (hd : d ≤ 0) (hf : Continuous f) (hc : HasCompactSupport f) (ε : ℝ) :
    ∃ b : ℝ × ℝ → ℝ, Integrable b ∧ ∀ z, ∀ᵐ y, ‖sheet d ε f z y‖ ≤ b y := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  let K := Prod.snd '' tsupport f
  have hk : IsCompact K := hc.image continuous_snd
  have hn : LocallyIntegrable (fun y : ℝ × ℝ => ‖y‖⁻¹) volume := by
    refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1)
      (by norm_num [Module.finrank_prod]) (by norm_num [Module.finrank_prod]) ?_ ?_
    · filter_upwards with y
      simp [Real.rpow_neg_one]
    · exact continuous_norm.measurable.inv.aestronglyMeasurable
  refine ⟨K.indicator (fun y => ‖y‖⁻¹ * |C|),
    (integrable_indicator_iff hk.measurableSet).mpr
      ((hn.integrableOn_isCompact hk).mul_const |C|), ?_⟩
  intro z
  filter_upwards [volume.ae_ne (0 : ℝ × ℝ)] with y hy
  unfold sheet
  by_cases h : y ∈ K
  · rw [Set.indicator_of_mem h, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
    · simpa only [one_div] using
        one_div_le_one_div_of_le (norm_pos_iff.mpr hy) (norm_le_height hd z y)
    by_cases hm : ((z.1, ε * √(radicand d (z,y))),y) ∈ tsupport f
    · exact (hC _ hm).trans (le_abs_self _)
    · rw [image_eq_zero_of_notMem_tsupport hm, norm_zero]
      exact abs_nonneg _
  · rw [Set.indicator_of_notMem h, image_eq_zero_of_notMem_tsupport (f := f)
      (fun hm => h ⟨_, hm, rfl⟩), smul_zero, norm_zero]

theorem sheet_integrable_all (hd : d ≤ 0) (hf : Continuous f) (hc : HasCompactSupport f)
    (ε : ℝ) (z : ℝ × ℝ) : Integrable (sheet d ε f z) := by
  obtain ⟨_,hb,h⟩ := sheet_bound hd hf hc ε
  exact hb.mono' (sheet_measurable hf d ε z) (h z)

/-- Each ordinary sheet has a continuous integral, including at `b = 0`. -/
theorem continuous_sheet_integral (hd : d ≤ 0) (hf : Continuous f) (hc : HasCompactSupport f)
    (ε : ℝ) : Continuous fun z => ∫ y, sheet d ε f z y := by
  obtain ⟨_,hb,h⟩ := sheet_bound hd hf hc ε
  apply continuous_of_dominated (sheet_measurable hf d ε) h hb
  filter_upwards [volume.ae_ne (0 : ℝ × ℝ)] with y hy
  have hr : Continuous (fun z => √(radicand d (z,y))) := by unfold radicand; fun_prop
  exact (hr.inv₀ fun z => ((norm_pos_iff.mpr hy).trans_le (norm_le_height hd z y)).ne').smul
    (hf.comp ((continuous_fst.prodMk (continuous_const.mul hr)).prodMk continuous_const))

theorem integral_eq_sub (hd : d ≤ 0) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (z : ℝ × ℝ) :
    integral d f z = (∫ y, sheet d 1 f z y) - ∫ y, sheet d (-1) f z y := by
  rw [← integral_sub (sheet_integrable_all hd hf.continuous hc 1 z)
    (sheet_integrable_all hd hf.continuous hc (-1) z)]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne (0 : ℝ × ℝ)] with y hy
  have hr := ((norm_pos_iff.mpr hy).trans_le (norm_le_height hd z y)).ne'
  simp only [sheet, one_mul, neg_mul, ← smul_sub, ← smul_density hf, inv_smul_smul₀ hr]

namespace Cone

/-- Radius in the plane of half-differences and symmetric entries. -/
def radius (y : ℝ × ℝ) : ℝ := √(y.1 ^ 2 + y.2 ^ 2)

variable {a ε : ℝ} (ha : a ^ 2 = 1) (he : ε ^ 2 = 1)

/-- A sheet of the cone of matrices with double eigenvalue `a`. -/
def point (ha : a ^ 2 = 1) (he : ε ^ 2 = 1) (y : ℝ × ℝ) : SL(2, ℝ) :=
  ⟨!![a + y.1, y.2 + ε * radius y; y.2 - ε * radius y, a - y.1], by
    simp [Matrix.det_fin_two]
    have hr : radius y ^ 2 = y.1 ^ 2 + y.2 ^ 2 := Real.sq_sqrt (by positivity)
    linear_combination ha + radius y ^ 2 * he + hr⟩

theorem coords (y : ℝ × ℝ) : matrixCoords (point ha he y) = ((a, ε * radius y), y) := by
  ext <;> simp [point, matrixCoords]

theorem square_zero (y : ℝ × ℝ) : ((point ha he y).val - a • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2 = 0 := by
  have hr : radius y ^ 2 = y.1 ^ 2 + y.2 ^ 2 := Real.sq_sqrt (by positivity)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [point, sq, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | ring1 | linear_combination -(radius y ^ 2) * he - hr

def eval (ha : a ^ 2 = 1) (he : ε ^ 2 = 1) (g : SL(2, ℝ) → ℂ) : ℂ :=
  ∫ y, (radius y)⁻¹ • g (point ha he y)

theorem sheet_zero (d : ℝ) (f : (ℝ × ℝ) × (ℝ × ℝ) → ℂ) :
    sheet d ε f (a, 0) = fun y => (radius y)⁻¹ • restrict f (point ha he y) := by
  funext y
  simp [restrict, coords, sheet, radicand, radius]

theorem integrable (g : groupTests) :
    Integrable fun y => (radius y)⁻¹ • g.val (point ha he y) := by
  obtain ⟨F,hF,hc,hg⟩ := exists_extension matrixCoords_proper.continuous g
  change restrict F = g.val at hg
  rw [← hg, ← sheet_zero ha he 0 F]
  exact sheet_integrable_all le_rfl hF.continuous hc _ _

theorem eval_restrict (d : ℝ) (f : (ℝ × ℝ) × (ℝ × ℝ) → ℂ) :
    eval ha he (restrict f) = ∫ y, sheet d ε f (a, 0) y := by
  rw [sheet_zero ha he]
  rfl

attribute [local instance high] torusTopology
variable [Fact (¬ IsSquare d)] {z₀ : Torus d}

omit [Fact (¬ IsSquare d)] in
lemma re_sq (hz : z₀.val.val.im = 0) : z₀.val.val.re ^ 2 = 1 := by
  have e := norm_one z₀
  rw [QuadraticAlgebra.norm_def, hz] at e
  linear_combination e

variable [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]

/-- The approach from the side `ε` of the torus picks out the cone of that sign. -/
theorem tendsto_groupOrbit (μ : Measure (SL(2, ℝ))) [μ.IsHaarMeasure]
    (g : groupTests) (hz : z₀.val.val.im = 0) :
    Tendsto (fun z : Torus d => |z.val.val.im| • groupOrbit μ g.val (embed d z))
      (𝓝[{z : Torus d | 0 < ε * z.val.val.im}] z₀)
      (𝓝 ((RealPlane.scale μ (negative d) : ℝ) • eval (re_sq hz) he g.val)) := by
  obtain ⟨F,hF,hc,hg⟩ := exists_extension matrixCoords_proper.continuous g
  change restrict F = g.val at hg
  rw [← hg, eval_restrict (re_sq hz) he d]
  have H := ((continuous_sheet_integral (negative d).le hF.continuous hc ε).comp
    (coords_continuous d)).const_smul (RealPlane.scale μ (negative d) : ℝ)
  have ht : Tendsto (fun z : Torus d => (RealPlane.scale μ (negative d) : ℝ) •
        ∫ y, sheet d ε F (z.val.val.re, z.val.val.im) y) (𝓝 z₀)
      (𝓝 ((RealPlane.scale μ (negative d) : ℝ) •
        ∫ y, sheet d ε F (z₀.val.val.re, z₀.val.val.im) y)) := H.tendsto z₀
  rw [hz] at ht
  refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hb : 0 < ε * z.val.val.im)
  rw [groupOrbit_sheet μ (negative d) hF.continuous hc he hb, smul_comm |z.val.val.im|,
    smul_inv_smul₀ (abs_ne_zero.mpr (right_ne_zero_of_mul hb.ne'))]

end Cone
end Langlands.Endoscopy.EllipticSL2.RealSheets
