import Langlands.Representation.RealReductive.PolynomialSphericalWeight
import Langlands.Representation.RealReductive.FullSliceAverageTraceBound
import Langlands.Representation.RealReductive.RegularCharacterTranslation

/-! # Spherical bounds for smoothed translates of tests -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Langlands.Analysis.OperatorIdeals
namespace Langlands.RealReductive.CompactCompression
open RealReductiveGroup XiLocalization HarishChandraSchwartz

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G) (d : R.IwasawaCoordinates) (r : ℝ)

local notation "K" => R.maximalCompact
private local instance : CompactSpace R.maximalCompact :=
  isCompact_iff_compactSpace.mp R.isMaximalCompact.1

private theorem product [m : MeasurableSpace K] [b : BorelSpace K] (x y : G) :
    ∫ k : K, sphericalXi d (x * (k : G) * y) ∂normalizedHaar K = sphericalXi d x * sphericalXi d y := by
  have he := b.measurable_eq
  subst m
  exact integral_sphericalXi_mul_compact_mul d x y

open private exists_cartanLength_succ_translate_le from
  Langlands.Representation.RealReductive.SphericalXiWeightTranslation

private theorem kernel_bound (hr : 0 ≤ r) (F : G → ℂ) (hf : Continuous F)
    (hc : HasCompactSupport F) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (g y : G) (k : K),
      ‖F (g⁻¹ * ((k : G)⁻¹ * y))‖ ≤ B * (1 + R.cartanLength g) ^ r *
        (1 + R.cartanLength y) ^ (-r) * sphericalXi d (y⁻¹ * (k : G) * g) := by
  obtain ⟨D,hD,hL⟩ := exists_cartanLength_succ_translate_le (R := R) R.isMaximalCompact.1 hc
  have hD' := zero_lt_one.trans_le hD
  have hratio : Continuous (fun z => ‖F z‖ / sphericalXi d z) :=
    hf.norm.div (continuous_sphericalXi d) (fun z => (sphericalXi_pos d z).ne')
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn hratio.continuousOn
  refine ⟨max 0 M * D ^ r, by positivity, fun g y k => ?_⟩
  let z := g⁻¹ * ((k : G)⁻¹ * y)
  have he : y⁻¹ * (k : G) * g = z⁻¹ := by simp [z, mul_assoc]
  rw [he, sphericalXi_inv]
  have hg := base_pos (R := R) g
  have hy := base_pos (R := R) y
  have hz := sphericalXi_pos d z
  by_cases hn : F z = 0
  · rw [hn, norm_zero]; positivity
  have hmem : z ∈ tsupport F := subset_tsupport F hn
  have hl := hL k.property hmem g
  rw [show (k : G) * g * z = y by dsimp [z]; group] at hl
  have hb := Real.rpow_le_rpow hy.le hl hr
  rw [Real.mul_rpow hD'.le hg.le] at hb
  have hm : ‖F z‖ / sphericalXi d z ≤ max 0 M :=
    (le_abs_self _).trans ((hM z hmem).trans (le_max_right ..))
  refine ((div_le_iff₀ hz).mp hm).trans (mul_le_mul_of_nonneg_right ?_ hz.le)
  rw [Real.rpow_neg hy.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hy _), mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (le_max_left ..)

variable [MeasurableSpace G] [BorelSpace G] (hI : R.IsInnerType)
  (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥) (a : C(R.maximalCompact, ℂ))

/-- The test whose integrated operator is `P π(g) P π(f)`. -/
def smoothedTest (a : C(R.maximalCompact, ℂ)) (g : R.zeroGroup) (f : TestFunction R 1) : TestFunction R 1 :=
  R.fullSliceLeftAverage (normalizedHaar R.maximalCompact) h₀ hs
    (R.leftTranslateTestFunction hI g (R.fullSliceLeftAverage (normalizedHaar R.maximalCompact) h₀ hs f a)) a

/-- The weighted test bound is uniform in the translating element. -/
theorem smoothedTest_bound (hr : 0 ≤ r) (f : TestFunction R 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (g : R.zeroGroup) (y : G),
      ‖(smoothedTest R hI h₀ hs a g f).val y‖ ≤ B * polynomialXi d r g * weight d r y := by
  let F := R.fullSliceLeftAverage (normalizedHaar R.maximalCompact) h₀ hs f a
  have hf : Continuous F.val ∧ HasCompactSupport F.val := by
    let := moduleNormedRing A
    let := moduleNormedAlgebra A
    let := R.expChartedSpace
    have h := (R.mem_testFunction_of_fullSlice h₀ hs).mp F.property
    exact ⟨h.1.continuous,h.2⟩
  obtain ⟨B,hB,h⟩ := kernel_bound R d r hr F.val hf.1 hf.2
  refine ⟨‖a‖ * B, by positivity, fun g y => ?_⟩
  let L := ‖a‖ * (B * (1 + R.cartanLength g) ^ r * (1 + R.cartanLength y) ^ (-r))
  have hc : Continuous (fun k : K => L * sphericalXi d (y⁻¹ * (k : G) * g)) :=
    continuous_const.mul ((continuous_sphericalXi d).comp
      ((continuous_const.mul continuous_subtype_val).mul_const (g : G)))
  change ‖∫ k : K, a k * F.val ((g : G)⁻¹ * ((k : G)⁻¹ * y)) ∂(normalizedHaar R.maximalCompact)‖ ≤ _
  refine (norm_integral_le_of_norm_le (hc.integrable_of_hasCompactSupport (μ := (normalizedHaar R.maximalCompact))
    (HasCompactSupport.of_compactSpace _)) (ae_of_all _ fun k => ?_)).trans ?_
  · dsimp only [L]
    rw [norm_mul, mul_assoc ‖a‖]
    exact mul_le_mul (a.norm_coe_le_norm k) (h g y k) (norm_nonneg _) (norm_nonneg _)
  · rw [integral_const_mul, product, sphericalXi_inv, polynomialXi, XiLocalization.weight]
    dsimp only [L]
    exact le_of_eq (by ring)

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  (π : HilbertRepresentation.{v,w} G) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]

omit [MeasurableSpace G] [BorelSpace G] in
private theorem integrated_left (g : R.zeroGroup) (f : TestFunction R 1) :
    integratedOperator π μ (R.leftTranslateTestFunction hI g f) =
      (π.action (g : G)).comp (integratedOperator π μ f) := by
  ext x
  rw [ContinuousLinearMap.comp_apply, integratedOperator_apply, integratedOperator_apply,
    ← (π.action (g : G)).integral_comp_comm (integrable_testFunction_action π μ f x),
    ← integral_mul_left_eq_self (μ := μ) (fun y : R.zeroGroup =>
      (R.leftTranslateTestFunction hI g f).val (y : G) • π.action (y : G) x) g]
  apply integral_congr_ae (ae_of_all _ fun y => ?_)
  simp

theorem integrated_smoothedTest (g : R.zeroGroup) (f : TestFunction R 1) :
    integratedOperator π μ (smoothedTest R hI h₀ hs a g f) =
      (average K (normalizedHaar R.maximalCompact) π a).comp ((π.action (g : G)).comp
        ((average K (normalizedHaar R.maximalCompact) π a).comp (integratedOperator π μ f))) := by
  rw [smoothedTest, R.integratedOperator_fullSliceLeftAverage, integrated_left,
    R.integratedOperator_fullSliceLeftAverage]
  rfl

open scoped ENNReal

include hI h₀ hs in
/-- A single finite spherical moment controls every smoothed trace. -/
theorem smoothedTrace_bound (hr : 0 ≤ r) (Θ : R.zeroGroup → ℂ)
    (hΘ : IsRegularCharacterFunction π 1 μ Θ)
    (hint : (∫⁻ y : R.zeroGroup, ENNReal.ofReal (XiLocalization.weight d r y) * ‖Θ y‖ₑ ∂μ) < ∞)
    (f : TestFunction R 1) :
    let P := average K (normalizedHaar R.maximalCompact) π a
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : G,
      ‖operatorTrace (P.comp ((π.action g).comp (P.comp (integratedOperator π μ f))))‖ ≤
        C * polynomialXi d r g := by
  obtain ⟨B,hB,h⟩ := smoothedTest_bound R d r hI h₀ hs a hr f
  let I := ∫⁻ y : R.zeroGroup, ENNReal.ofReal (XiLocalization.weight d r y) * ‖Θ y‖ₑ ∂μ
  refine ⟨I.toReal * B, by positivity, fun g => ?_⟩
  let x : R.zeroGroup := ⟨g, by rw [h₀]; exact Subgroup.mem_top g⟩
  let F := smoothedTest R hI h₀ hs a x f
  have ht := ((hasTraceOn_iff_integratedOperator π μ F _).mp (hΘ.2.2 F.val F.property)).2
  rw [← integrated_smoothedTest R hI h₀ hs a π μ x f, ht]
  have hg := polynomialXi_pos d r g
  rw [mul_assoc, mul_comm I.toReal, ← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm,
    ENNReal.ofReal_mul (mul_nonneg hB hg.le), ENNReal.ofReal_toReal hint.ne]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro y
  dsimp only
  rw [← ofReal_norm, norm_mul, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm (Θ y),
    ← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hB hg.le)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (h x y)) _

end Langlands.RealReductive.CompactCompression
