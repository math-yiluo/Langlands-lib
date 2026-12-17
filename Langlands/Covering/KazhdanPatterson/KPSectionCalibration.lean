import Langlands.Covering.KazhdanPatterson.KPSectionPeriodDetection
import Langlands.Covering.KazhdanPatterson.KPArchComplexPositivity
import Langlands.Covering.KazhdanPatterson.KPArchPowerFactors
import Langlands.Covering.KazhdanPatterson.KPTraceTensorConvolution

/-! # Calibrating a finite place with complex radial factors -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory QuotientIntegration BaseChange JacquetLanglands Filter
open TraceFormula Global KTheory NumberField KPArchRadial KPArchRadial.ComplexPlace
open scoped NNReal Classical Matrix.Norms.Operator
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
private local instance : MeasurableSpace ℝ≥0ˣ := borel _

/-- Constant phase on the conjugacy class with nonzero initial value. -/
def KPSectionDetectsAt {Y : Type*} [Group Y] (x : Y) (f : Y → ℂ) : Prop :=
  f x ≠ 0 ∧ ∀ g, ∃ s : ℝ, 0 ≤ s ∧ f (g⁻¹ * x * g) / f x = s

theorem kpSectionDetectsAt_of_constant {Y : Type*} [Group Y] {x : Y} {f : Y → ℂ}
    (hx : f x ≠ 0) (h : ∀ g, f (g⁻¹ * x * g) ≠ 0 → f (g⁻¹ * x * g) = f x) :
    KPSectionDetectsAt x f := by
  refine ⟨hx, fun g => ?_⟩
  by_cases he : f (g⁻¹ * x * g) = 0
  · exact ⟨0, le_rfl, by rw [he, zero_div, Complex.ofReal_zero]⟩
  · exact ⟨1, zero_le_one, by rw [h g he, div_self hx, Complex.ofReal_one]⟩

variable {K : Type} [Field K] [NumberField K] {r n : ℕ} [NeZero n]
local notation "V" => KTheory.NumberFieldPlace K
local notation "H" => AdelicGL.determinantNormOne K r
local notation "ι" => kpTraceNormOneEmbedding K r
local notation "X" => RationalGL K r
local notation "L" => fun w => GeneralLinear r (KTheory.placeCompletion K w)
local notation "B" => fun w => baseChange K (KTheory.placeCompletion K w) r
local notation "Δ" => adelicDeterminantNormOneRational K r
local notation "Tensors" => ∀ w : V, (L) w → ℂ

private theorem exists_replacement (v : Global.FinitePlace K) (x : (L) (.inl v)) :
    ∃ a : (L) (.inl v) → ℂ, Continuous a ∧ HasCompactSupport a ∧ KPSectionDetectsAt x a := by
  let e := Homeomorph.mulLeft x⁻¹
  let f := kpTraceLinearTailUnit (r := r) (.inl v)
  have h := kpTraceLinearTailUnit_test (r := r) v
  refine ⟨f ∘ e, h.1.continuous.comp e.continuous, h.2.comp_homeomorph e, ?_⟩
  have he : (f ∘ e) x = 1 := by
    change f (x⁻¹ * x) = _
    rw [inv_mul_cancel]
    exact ite_eq_left (Subgroup.one_mem _)
  refine kpSectionDetectsAt_of_constant (ne_of_eq_of_ne he one_ne_zero) ?_
  intro g hg
  rw [he]
  simp only [Function.comp_apply, f, kpTraceLinearTailUnit] at hg ⊢
  split at hg
  · exact ite_eq_left (by assumption)
  · exact (hg rfl).elim

variable [IsTotallyComplex K] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  (C : KPTraceCoverData hζ r c)
local notation "D" => C.datum
local notation "I" => NumberField.InfinitePlace K
local notation "Covers" => ∀ w : V, ((D).localCocycle w).Extension → ℂ

variable (n) in
/-- One choice of radii detecting `x` simultaneously for all smoothing powers. -/
def kpSectionDetectionRadius (x : X) (i : I) : ℝ :=
  detectionBound (IsTotallyComplex.isComplex i) n ((B) (.inr i) x) + 1

variable [MeasurableSpace (GeneralLinear r ℂ)] [BorelSpace (GeneralLinear r ℂ)]
  (m : Measure (GeneralLinear r ℂ)) [m.IsHaarMeasure]

private theorem detection_arch {x : X} {f : Tensors} {u : Covers} {j : ℕ}
    (ha : HasArchPowerFactors C m (kpSectionDetectionRadius n x) j f u)
    (hf : ∀ v : Global.FinitePlace K, KPSectionDetectsAt ((B) (.inl v) x) (f (.inl v))) :
    KPSectionOrbitDetection x f := by
  rintro (v|i)
  · simp only [kpSectionLinearSlice_finite]
    exact ⟨(hf v).1, fun _ => (hf v).2⟩
  · rw [ha.1 i]
    let a := (B) (.inr i) x
    let R := kpSectionDetectionRadius n x i
    let h := IsTotallyComplex.isComplex i
    let g := linearPower h m n R j
    have hp : 0 < (g a).re := linearPower_pos h n m (lt_add_one _) j
    have he (y : (L) (.inr i)) : g y = ((g y).re : ℂ) :=
      Complex.ext rfl (linearPower_nonneg h n m R j y).2
    refine ⟨fun hz => hp.ne' (congrArg Complex.re hz), fun t k => ?_⟩
    let y := kpSectionScalar r (.inr i) t * (k⁻¹ * a * k)
    refine ⟨(g y).re / (g a).re, div_nonneg (linearPower_nonneg h n m R j y).1 hp.le, ?_⟩
    change g y / g a = _
    rw [Complex.ofReal_div, ← he, ← he]

set_option maxHeartbeats 1200000 in
/-- Replace the distinguished factor by a translated integral subgroup indicator.
The same radii work for any convolution power and any factors detecting the
chosen rational conjugacy class at the remaining finite places. -/
theorem kpSectionCalibration_of_archPowerFactors (hr : 0 < r) [T2Space H] [LocallyCompactSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure] {x : X} (hx : IsRegularElliptic (x ^ n))
    (b : TwistedGeometricMeasures Δ (MonoidHom.id _) (ι x) μ) (v : Global.FinitePlace K)
    {f : Tensors} {u : Covers} {j : ℕ}
    (ha : HasArchPowerFactors C m (kpSectionDetectionRadius n x) j f u)
    (hd : ∀ w : Global.FinitePlace K, w ≠ v → KPSectionDetectsAt ((B) (.inl w) x) (f (.inl w)))
    (ht : letI := C.topology; kpTraceTensorFactors D C.ε.val f u) :
    KPSectionCalibration hr n α x b.orbital v f := by
  let := C.topology
  obtain ⟨a,hc,hk,hp⟩ := exists_replacement v ((B) (.inl v) x)
  let f₀ : Tensors := Function.update f (.inl v) a
  have h₀ : f₀ (.inl v) = a := Function.update_self _ _ _
  have h₁ (w : V) (hw : w ≠ .inl v) : f₀ w = f w := Function.update_of_ne hw _ _
  refine ⟨f₀, h₁, ?_⟩
  have ht₀ : kpTraceTensorFactors D C.ε.val f₀ u := by
    refine ⟨?_, ?_, ?_, ht.2.2.2⟩
    · intro w
      by_cases hw : w = .inl v
      · rw [hw, h₀]; exact hc
      · rw [h₁ w hw]; exact ht.1 w
    · intro w
      by_cases hw : w = .inl v
      · rw [hw, h₀]; exact hk
      · rw [h₁ w hw]; exact ht.2.1 w
    · filter_upwards [ht.2.2.1, eventually_cofinite_ne (Sum.inl v : V)] with w h hw
      rw [h₁ w hw]
      exact h
  have hl := ht₀.restrictedLinear D
  apply kpSectionLinearPeriod_ne_zero hr α hx b hl.cont hl.compact hl.level
  apply detection_arch C m (u := u) (j := j)
  · exact ⟨fun i => (h₁ _ (Sum.inr_ne_inl)).trans (ha.1 i), ha.2⟩
  · intro w
    by_cases hw : w = v
    · rw [hw, h₀]; exact hp
    · rw [h₁ _ (mt Sum.inl.inj hw)]; exact hd w hw

end Langlands.KazhdanPatterson
