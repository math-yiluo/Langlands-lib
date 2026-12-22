import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Fourier coefficients after a finite difference in the root variable -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.RootFourier

open MeasureTheory MeasureTheory.Measure Filter
open scoped ContDiff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The character pairing in the root coordinate, including its scaling. -/
structure Pairing (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  ψ : V → V → ℂ
  symm : ∀ x y, ψ x y = ψ y x
  add : ∀ x t y, ψ (x + t) y = ψ x y * ψ t y
  unit : ∀ x y, ‖ψ x y‖ = 1
  cont : Continuous (Function.uncurry ψ)
  smooth : ∀ t, ContDiff ℝ ∞ (ψ t)

/-- Take the difference with the translate by `t`. -/
def difference (t : V) (f : V → ℂ) (x : V) : ℂ := f x - f (x - t)

namespace Pairing

variable (p : Pairing V) (μ : Measure V)

def transform (f : V → ℂ) (y : V) : ℂ := ∫ x, f x * p.ψ x y ∂μ

/-- The Fourier identity tested on the smooth compactly supported functions. -/
structure Represents (K M : V → ℂ) : Prop where
  localInt : LocallyIntegrable M μ
  test : ∀ f : V → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
    Integrable (fun x => K x * p.transform μ f x) μ ∧
      (∫ x, K x * p.transform μ f x ∂μ) = ∫ y, f y * M y ∂μ

variable {μ} {f K M : V → ℂ}

omit [FiniteDimensional ℝ V] in
private theorem continuous_transform (hf : Integrable f μ) : Continuous (p.transform μ f) := by
  apply continuous_of_dominated (bound := fun x => ‖f x‖)
  · intro y
    exact hf.aestronglyMeasurable.mul
      (p.cont.comp (continuous_id.prodMk (continuous_const (y := y)))).aestronglyMeasurable
  · exact fun y => Eventually.of_forall fun x => by simp [p.unit]
  · exact hf.norm
  · exact Eventually.of_forall fun x => continuous_const.mul (p.smooth x).continuous

private theorem symmetric [SFinite μ] (hf : Integrable f μ) (hK : Integrable K μ) :
    (∫ y, f y * p.transform μ K y ∂μ) = ∫ x, K x * p.transform μ f x ∂μ := by
  simp only [transform, ← integral_const_mul]
  have hi : Integrable (fun z : V × V => f z.1 * (K z.2 * p.ψ z.2 z.1)) (μ.prod μ) := by
    simp_rw [← mul_assoc]
    exact (hf.mul_prod hK).mul_bdd (c := 1)
      (p.cont.comp continuous_swap).aestronglyMeasurable
      (Eventually.of_forall fun z => (p.unit _ _).le)
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards with y
  rw [p.symm x y, mul_left_comm]

omit [FiniteDimensional ℝ V] [BorelSpace V] in
private theorem shift (t x : V) :
    p.transform μ (fun y => f y * p.ψ t y) x = p.transform μ f (x + t) := by
  apply integral_congr_ae
  filter_upwards with y
  rw [p.symm y (x + t), p.add, p.symm x y]
  ring

variable [IsAddRightInvariant μ]

omit [FiniteDimensional ℝ V] in
private theorem test_difference (h : p.Represents μ K M) (t : V) (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) :
    (∫ x, difference t K x * p.transform μ f x ∂μ) =
      ∫ y, f y * ((1 - p.ψ t y) * M y) ∂μ := by
  obtain ⟨hi, he⟩ := h.test f hf hs
  have hf' : ContDiff ℝ ∞ (fun y => f y * p.ψ t y) := hf.mul (p.smooth t)
  have hs' : HasCompactSupport (fun y => f y * p.ψ t y) := hs.mul_right
  obtain ⟨hi', he'⟩ := h.test _ hf' hs'
  simp_rw [shift] at hi' he'
  have htr : (fun x => K (x - t) * p.transform μ f x) =
      (fun x => K (x - t) * p.transform μ f (x - t + t)) := by simp
  have ht : Integrable (fun x => K (x - t) * p.transform μ f x) μ := by
    rw [htr]
    exact hi'.comp_sub_right t
  have h₁ : Integrable (fun y => f y * M y) μ :=
    h.localInt.integrable_smul_left_of_hasCompactSupport hf.continuous hs
  have h₂ : Integrable (fun y => f y * p.ψ t y * M y) μ :=
    h.localInt.integrable_smul_left_of_hasCompactSupport hf'.continuous hs'
  simp only [difference, sub_mul]
  rw [integral_sub hi ht, he, htr, integral_sub_right_eq_self
    (fun x => K x * p.transform μ f (x + t)) t, he', ← integral_sub h₁ h₂]
  apply integral_congr_ae
  filter_upwards with y
  ring

section Convolution

omit [FiniteDimensional ℝ V] [NormedSpace ℝ V] in
private theorem diff_convolution {g : V → ℂ}
    (hi : ∀ b, Integrable (fun x => K x * f (b - x)) μ)
    (hg : ∀ b, g b = ∫ x, K x * f (b - x) ∂μ) (t b : V) :
    difference t g b = ∫ x, difference t K x * f (b - x) ∂μ := by
  have htr : (fun x => K (x - t) * f (b - x)) = (fun x => K (x - t) * f (b - t - (x - t))) :=
    funext fun x => by rw [sub_sub_sub_cancel_right]
  have ht : Integrable (fun x => K (x - t) * f (b - x)) μ := by
    rw [htr]
    exact (hi (b - t)).comp_sub_right t
  simp only [difference, sub_mul]
  rw [integral_sub (hi b) ht, htr, integral_sub_right_eq_self (fun x => K x * f (b - t - x)) t,
    hg b, hg (b - t)]

variable [SFinite μ]

private theorem transform_convolution (hf : Integrable f μ) (hK : Integrable K μ) (y : V) :
    p.transform μ (fun b => ∫ x, K x * f (b - x) ∂μ) y =
      p.transform μ K y * p.transform μ f y := by
  have hi {u : V → ℂ} (hu : Integrable u μ) :
      Integrable (fun x => u x * p.ψ x y) μ :=
    hu.mul_bdd (c := 1) (p.cont.comp
      (continuous_id.prodMk (continuous_const (y := y)))).aestronglyMeasurable
      (Eventually.of_forall fun _ => (p.unit _ _).le)
  refine Eq.trans ?_ (integral_convolution (ContinuousLinearMap.mul ℂ ℂ) (hi hK) (hi hf))
  apply integral_congr_ae
  filter_upwards with b
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with x
  change K x * f (b - x) * p.ψ b y = K x * p.ψ x y * (f (b - x) * p.ψ (b - x) y)
  rw [show p.ψ b y = p.ψ (b - x) y * p.ψ x y by
    rw [← p.add, sub_add_cancel]]
  ring

end Convolution

variable [IsFiniteMeasureOnCompacts μ] [IsOpenPosMeasure μ] [SFinite μ]

/-- The difference has the expected Fourier transform at every regular point
of the representing density, provided the difference is integrable. -/
theorem transform_difference (h : p.Represents μ K M) {t : V} (ht : Integrable (difference t K) μ)
    {S : Set V} (ho : IsOpen S) (hc : ContinuousOn M S) {y : V} (hy : y ∈ S) :
    p.transform μ (difference t K) y = (1 - p.ψ t y) * M y := by
  have H : LocallyIntegrable (fun z => (1 - p.ψ t z) * M z) μ := by
    rw [locallyIntegrable_iff]
    intro s hs
    refine (h.localInt.integrableOn_isCompact hs).bdd_mul (c := 2)
      (continuous_const.sub (p.smooth t).continuous).aestronglyMeasurable ?_
    filter_upwards with z
    exact (norm_sub_le _ _).trans (by simp [p.unit]; norm_num)
  have ha : p.transform μ (difference t K) =ᵐ[μ] fun z => (1 - p.ψ t z) * M z := by
    apply ae_eq_of_integral_contDiff_smul_eq (p.continuous_transform ht).locallyIntegrable H
    intro g hg hs
    have hf : ContDiff ℝ ∞ (fun x => (g x : ℂ)) := Complex.ofRealCLM.contDiff.comp hg
    have hs' : HasCompactSupport (fun x => (g x : ℂ)) := hs.comp_left (g := Complex.ofReal) rfl
    simp only [Complex.real_smul]
    exact (p.symmetric (hf.continuous.integrable_of_hasCompactSupport hs') ht).trans
      (p.test_difference h t hf hs')
  exact Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae ha) ho
    (p.continuous_transform ht).continuousOn
    ((continuous_const.sub (p.smooth t).continuous).continuousOn.mul hc) hy

/-- A Fourier coefficient defined by subtracting a translate before integration. -/
def regularized (μ : Measure V) (t : V) (g : V → ℂ) (y : V) : ℂ :=
  p.transform μ (difference t g) y / (1 - p.ψ t y)

theorem regularized_convolution (h : p.Represents μ K M) {t : V}
    (ht : Integrable (difference t K) μ) {S : Set V} (ho : IsOpen S)
    (hc : ContinuousOn M S) {y : V} (hy : y ∈ S) (hne : p.ψ t y ≠ 1)
    (hf : Integrable f μ) {g : V → ℂ}
    (hi : ∀ b, Integrable (fun x => K x * f (b - x)) μ)
    (hg : ∀ b, g b = ∫ x, K x * f (b - x) ∂μ) :
    Integrable (difference t g) μ ∧ p.regularized μ t g y = M y * p.transform μ f y := by
  have he := funext (diff_convolution hi hg t)
  rw [regularized, he]
  refine ⟨ht.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hf, ?_⟩
  rw [p.transform_convolution hf ht, p.transform_difference h ht ho hc hy,
    div_eq_iff (sub_ne_zero.mpr (Ne.symm hne))]
  ring

end Pairing
end Langlands.Endoscopy.GenericIntertwining.RootFourier
