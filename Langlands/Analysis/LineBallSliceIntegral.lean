import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Integrals over regions sliced into segments, and the slices of a ball by lines -/

noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace

set_option autoImplicit false

namespace Langlands.Analysis

section Slices

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The quantity `Δ = ⟪e, v⟫² - ‖e‖² (‖v‖² - R²)`. Writing the unscaled quadratic polynomial
`‖v + t • e‖² - R²` in `t` as `a t² + 2 b t + c` with `a = ‖e‖²`, `b = ⟪e, v⟫` and
`c = ‖v‖² - R²`, it is the reduced discriminant `b² - a c`; the ordinary discriminant is `4 Δ`.
Completing the square gives
`‖e‖² (‖v + t • e‖² - R²) = (‖e‖² t + ⟪e, v⟫)² - lineBallDiscriminant v e R`
(`sq_mul_norm_add_smul_sq_sub`); for `e ≠ 0` and `R ≥ 0` the inequality `‖v + t • e‖ ≤ R` is
therefore equivalent to `(‖e‖² t + ⟪e, v⟫)² ≤ lineBallDiscriminant v e R`
(`norm_add_smul_le_iff`). -/
def lineBallDiscriminant (v e : E) (R : ℝ) : ℝ :=
  ⟪e, v⟫ ^ 2 - ‖e‖ ^ 2 * (‖v‖ ^ 2 - R ^ 2)

/-- The lower endpoint `(-⟪e, v⟫ - √Δ) / ‖e‖²`, `Δ = lineBallDiscriminant v e R`, used for
integration over the parameters `t` with `‖v + t • e‖ ≤ R`. For `e ≠ 0` and `R ≥ 0` these
parameters form the closed interval from `lineBallLow` to `lineBallHigh` when `Δ ≥ 0`
(`lineBall_eq_Icc`) and the empty set when `Δ < 0` (`lineBall_eq_empty`); in both cases they
agree almost everywhere with the half-open interval between the two values
(`lineBall_ae_eq_Ioc`). -/
def lineBallLow (v e : E) (R : ℝ) : ℝ :=
  (-⟪e, v⟫ - √(lineBallDiscriminant v e R)) / ‖e‖ ^ 2

/-- The upper endpoint `(-⟪e, v⟫ + √Δ) / ‖e‖²`, `Δ = lineBallDiscriminant v e R`; see
`lineBallLow`. -/
def lineBallHigh (v e : E) (R : ℝ) : ℝ :=
  (-⟪e, v⟫ + √(lineBallDiscriminant v e R)) / ‖e‖ ^ 2

theorem lineBallLow_le_lineBallHigh (v e : E) (R : ℝ) : lineBallLow v e R ≤ lineBallHigh v e R := by
  unfold lineBallLow lineBallHigh
  have h := Real.sqrt_nonneg (lineBallDiscriminant v e R)
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Completing the square in `‖v + t • e‖² - R²`. -/
theorem sq_mul_norm_add_smul_sq_sub (v e : E) (R t : ℝ) :
    ‖e‖ ^ 2 * (‖v + t • e‖ ^ 2 - R ^ 2) =
      (‖e‖ ^ 2 * t + ⟪e, v⟫) ^ 2 - lineBallDiscriminant v e R := by
  rw [norm_add_sq_real, norm_smul, real_inner_smul_right, real_inner_comm, Real.norm_eq_abs,
    mul_pow, sq_abs, lineBallDiscriminant]
  ring

theorem norm_add_smul_le_iff {v e : E} (he : e ≠ 0) {R : ℝ} (hR : 0 ≤ R) (t : ℝ) :
    ‖v + t • e‖ ≤ R ↔ (‖e‖ ^ 2 * t + ⟪e, v⟫) ^ 2 ≤ lineBallDiscriminant v e R := by
  have ha : 0 < ‖e‖ ^ 2 := by positivity
  have key := sq_mul_norm_add_smul_sq_sub v e R t
  rw [← sq_le_sq₀ (norm_nonneg _) hR]
  constructor
  · intro h
    nlinarith
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    nlinarith

/-- The parameters `t` with `‖v + t • e‖ ≤ R` lie between `lineBallLow` and `lineBallHigh`. -/
theorem lineBall_subset_Icc {v e : E} (he : e ≠ 0) {R : ℝ} (hR : 0 ≤ R) :
    {t : ℝ | ‖v + t • e‖ ≤ R} ⊆ Icc (lineBallLow v e R) (lineBallHigh v e R) := by
  intro t ht
  have ha : 0 < ‖e‖ ^ 2 := by positivity
  have h := (norm_add_smul_le_iff he hR t).mp ht
  have habs := abs_le.mp (Real.abs_le_sqrt h)
  constructor
  · rw [lineBallLow, div_le_iff₀ ha]
    linarith
  · rw [lineBallHigh, le_div_iff₀ ha]
    linarith

/-- The parameters strictly between `lineBallLow` and `lineBallHigh` satisfy
`‖v + t • e‖ ≤ R`. -/
theorem Ioo_subset_lineBall {v e : E} (he : e ≠ 0) {R : ℝ} (hR : 0 ≤ R) :
    Ioo (lineBallLow v e R) (lineBallHigh v e R) ⊆ {t : ℝ | ‖v + t • e‖ ≤ R} := by
  intro t ht
  have ha : 0 < ‖e‖ ^ 2 := by positivity
  show ‖v + t • e‖ ≤ R
  rw [norm_add_smul_le_iff he hR t]
  have h1 := ht.1
  have h2 := ht.2
  rw [lineBallLow, div_lt_iff₀ ha] at h1
  rw [lineBallHigh, lt_div_iff₀ ha] at h2
  have hpos : 0 < √(lineBallDiscriminant v e R) := by linarith
  have hD : 0 ≤ lineBallDiscriminant v e R := le_of_lt (Real.sqrt_pos.mp hpos)
  have hlt := sq_lt_sq' (by linarith : -√(lineBallDiscriminant v e R) < ‖e‖ ^ 2 * t + ⟪e, v⟫)
    (by linarith : ‖e‖ ^ 2 * t + ⟪e, v⟫ < √(lineBallDiscriminant v e R))
  rw [Real.sq_sqrt hD] at hlt
  exact hlt.le

/-- If the discriminant is nonnegative, the parameters `t` with `‖v + t • e‖ ≤ R` form the
closed interval between `lineBallLow v e R` and `lineBallHigh v e R` (a single point when the
discriminant vanishes). -/
theorem lineBall_eq_Icc {v e : E} (he : e ≠ 0) {R : ℝ} (hR : 0 ≤ R)
    (hD : 0 ≤ lineBallDiscriminant v e R) :
    {t : ℝ | ‖v + t • e‖ ≤ R} = Icc (lineBallLow v e R) (lineBallHigh v e R) := by
  refine (lineBall_subset_Icc he hR).antisymm fun t ht => ?_
  have ha : 0 < ‖e‖ ^ 2 := by positivity
  show ‖v + t • e‖ ≤ R
  rw [norm_add_smul_le_iff he hR t]
  have h1 := ht.1
  have h2 := ht.2
  rw [lineBallLow, div_le_iff₀ ha] at h1
  rw [lineBallHigh, le_div_iff₀ ha] at h2
  have hle := sq_le_sq' (by linarith : -√(lineBallDiscriminant v e R) ≤ ‖e‖ ^ 2 * t + ⟪e, v⟫)
    (by linarith : ‖e‖ ^ 2 * t + ⟪e, v⟫ ≤ √(lineBallDiscriminant v e R))
  rwa [Real.sq_sqrt hD] at hle

/-- If the discriminant is negative, no parameter `t` satisfies `‖v + t • e‖ ≤ R`. -/
theorem lineBall_eq_empty {v e : E} (he : e ≠ 0) {R : ℝ} (hR : 0 ≤ R)
    (hD : lineBallDiscriminant v e R < 0) : {t : ℝ | ‖v + t • e‖ ≤ R} = ∅ := by
  ext t
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
  intro ht
  have h := (norm_add_smul_le_iff he hR t).mp ht
  linarith [sq_nonneg (‖e‖ ^ 2 * t + ⟪e, v⟫)]

/-- Up to a null set, the parameters `t` with `‖v + t • e‖ ≤ R` form the half-open interval
`(lineBallLow v e R, lineBallHigh v e R]`; this holds also when that set is empty or a single
point. -/
theorem lineBall_ae_eq_Ioc {v e : E} (he : e ≠ 0) {R : ℝ} (hR : 0 ≤ R) :
    {t : ℝ | ‖v + t • e‖ ≤ R} =ᵐ[volume] Ioc (lineBallLow v e R) (lineBallHigh v e R) := by
  refine (ae_eq_set.mpr ⟨?_, ?_⟩).trans Ioc_ae_eq_Icc.symm
  · rw [sdiff_eq_empty.mpr (lineBall_subset_Icc he hR), measure_empty]
  · refine measure_mono_null (t := {lineBallLow v e R, lineBallHigh v e R}) ?_
      ((toFinite _).measure_zero _)
    intro t ht
    obtain ⟨⟨h1, h2⟩, hn⟩ := ht
    by_contra hne
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
    exact hn (Ioo_subset_lineBall he hR ⟨lt_of_le_of_ne h1 (Ne.symm hne.1),
      lt_of_le_of_ne h2 hne.2⟩)

end Slices

section Fubini

variable {X : Type*} [MeasurableSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Integrating over a region sliced into segments.** Let `D ⊆ X × ℝ` be measurable and,
for almost every `x`, let the slice `{t | (x, t) ∈ D}` agree up to a null set with the interval
`(lo x, hi x]`, where `lo x ≤ hi x`. If `f` is integrable on `D`, then the segment integrals
`∫_{lo x}^{hi x} f (x, t) dt` are integrable in `x`, and their integral is the integral of `f`
over `D`. -/
theorem setIntegral_eq_integral_intervalIntegral (μ : Measure X) [SFinite μ] (f : X × ℝ → F)
    {D : Set (X × ℝ)} (hD : MeasurableSet D) (lo hi : X → ℝ)
    (hlohi : ∀ᵐ x ∂μ, lo x ≤ hi x)
    (hslice : ∀ᵐ x ∂μ, Prod.mk x ⁻¹' D =ᵐ[volume] Ioc (lo x) (hi x))
    (hf : IntegrableOn f D (μ.prod volume)) :
    Integrable (fun x => ∫ t in lo x..hi x, f (x, t)) μ ∧
      ∫ p in D, f p ∂(μ.prod volume) = ∫ x, (∫ t in lo x..hi x, f (x, t)) ∂μ := by
  have hind : Integrable (D.indicator f) (μ.prod volume) := (integrable_indicator_iff hD).mpr hf
  have hslice' : ∀ᵐ x ∂μ, ∫ t, D.indicator f (x, t) = ∫ t in lo x..hi x, f (x, t) := by
    filter_upwards [hlohi, hslice] with x hle hx
    have hfun : (fun t => D.indicator f (x, t)) =
        (Prod.mk x ⁻¹' D).indicator (fun t => f (x, t)) := by
      funext t
      rfl
    rw [hfun, integral_indicator (measurable_prodMk_left hD), setIntegral_congr_set hx,
      intervalIntegral.integral_of_le hle]
  refine ⟨hind.integral_prod_left.congr hslice', ?_⟩
  rw [← integral_indicator hD, integral_prod _ hind]
  exact integral_congr_ae hslice'

/-- **Integrating over a tube cut out by a ball.** Let `μ` be an s-finite measure on `X`,
`v x` a family of base points in a real inner product space `E`, `e` a nonzero direction and
`R ≥ 0`, and suppose that the region `{(x, t) | ‖v x + t • e‖ ≤ R}` is measurable and that `f`
is integrable on it for `μ.prod volume`. Then the interval integrals of `f (x, ·)` from
`lineBallLow (v x) e R` to `lineBallHigh (v x) e R` are integrable in `x`, and their integral
is the integral of `f` over the region. -/
theorem setIntegral_lineBall_eq_integral_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (μ : Measure X) [SFinite μ] (f : X × ℝ → F) (v : X → E) {e : E}
    (he : e ≠ 0) {R : ℝ} (hR : 0 ≤ R)
    (hD : MeasurableSet {p : X × ℝ | ‖v p.1 + p.2 • e‖ ≤ R})
    (hf : IntegrableOn f {p : X × ℝ | ‖v p.1 + p.2 • e‖ ≤ R} (μ.prod volume)) :
    Integrable (fun x => ∫ t in lineBallLow (v x) e R..lineBallHigh (v x) e R, f (x, t)) μ ∧
      ∫ p in {p : X × ℝ | ‖v p.1 + p.2 • e‖ ≤ R}, f p ∂(μ.prod volume) =
        ∫ x, (∫ t in lineBallLow (v x) e R..lineBallHigh (v x) e R, f (x, t)) ∂μ :=
  setIntegral_eq_integral_intervalIntegral μ f hD _ _
    (Filter.Eventually.of_forall fun x => lineBallLow_le_lineBallHigh (v x) e R)
    (Filter.Eventually.of_forall fun x => lineBall_ae_eq_Ioc (v := v x) he hR) hf

end Fubini

end Langlands.Analysis
