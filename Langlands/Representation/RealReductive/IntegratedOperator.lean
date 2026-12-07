import Langlands.Analysis.OperatorTrace
import Langlands.Representation.RealReductive.Representation
import Langlands.Representation.RealReductive.SplitComponent
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Integrated operators and traces on subgroup test functions -/

noncomputable section

open Langlands.Analysis.OperatorIdeals Langlands.LinearLieGroup MeasureTheory

set_option autoImplicit false

namespace Langlands.RealReductive

section Trace

variable {G : Type*} [Group G] [TopologicalSpace G]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Every orbit multiplied by the test is integrable on `H`, and its Bochner
integral is the value of `T` on that vector. -/
def HasIntegratedOperator [CompleteSpace V] (π : G →* (V →L[ℂ] V)) (H : Subgroup G)
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H) (f : G → ℂ) (T : V →L[ℂ] V) : Prop :=
  ∀ x : V, Integrable (fun h : H => f (h : G) • π (h : G) x) μ ∧
    T x = ∫ h : H, f (h : G) • π (h : G) x ∂μ

/-- The integrated operator on `H` is trace class and has trace `c`. -/
def HasTraceOn [CompleteSpace V] (π : G →* (V →L[ℂ] V)) (H : Subgroup G)
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H) (f : G → ℂ) (c : ℂ) : Prop :=
  ∃ T : V →L[ℂ] V, IsTraceClass T ∧ operatorTrace T = c ∧
    HasIntegratedOperator π H μ f T

/-- The vectorwise integral of `f(h) π(h) B` on `H` is trace class and has trace `c`. -/
def HasTwistedTraceOn [CompleteSpace V] (π : G →* (V →L[ℂ] V)) (H : Subgroup G)
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H) (f : G → ℂ)
    (B : V →L[ℂ] V) (c : ℂ) : Prop :=
  ∃ T : V →L[ℂ] V, IsTraceClass T ∧ operatorTrace T = c ∧
    ∀ x : V, Integrable (fun h : H => f (h : G) • π (h : G) (B x)) μ ∧
      T x = ∫ h : H, f (h : G) • π (h : G) (B x) ∂μ

end Trace

section Slice

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (π : HilbertRepresentation G)
  [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  (μ : Measure R.zeroGroup) [IsFiniteMeasureOnCompacts μ]
  {χ : R.splitComponent →* ℂˣ} (f : TestFunction R χ)

/-- The orbit of each Hilbert vector multiplied by the test is Bochner
integrable on `⁰G`. -/
theorem integrable_testFunction_action (x : π.Space) :
    Integrable (fun h : R.zeroGroup => f.val (h : G) • π.action (h : G) x) μ := by
  obtain ⟨hsmooth, hcompact, _⟩ := (mem_testFunction R).mp f.property
  have hf : Continuous (fun h : R.zeroGroup => f.val (h : G)) := by
    let := moduleNormedRing 𝔸
    let := moduleNormedAlgebra 𝔸
    let := R.expChartedSpace
    exact hsmooth.continuous.comp continuous_subtype_val
  have hπ : Continuous (fun h : R.zeroGroup => π.action (h : G) x) :=
    π.continuous_action.comp (continuous_subtype_val.prodMk continuous_const)
  exact (hf.smul hπ).integrable_of_hasCompactSupport hcompact.smul_right

/-- The vectorwise integrals of a test function over `⁰G` define a bounded
operator on the Hilbert space of the representation. -/
def integratedOperator : π.Space →L[ℂ] π.Space := by
  let T : π.Space →ₗ[ℂ] π.Space :=
    { toFun := fun x => ∫ h : R.zeroGroup, f.val (h : G) • π.action (h : G) x ∂μ
      map_add' := fun x y => by
        simp only [map_add, smul_add]
        exact integral_add (integrable_testFunction_action π μ f x)
          (integrable_testFunction_action π μ f y)
      map_smul' := fun c x => by
        simp only [map_smul, RingHom.id_apply]
        simp_rw [smul_comm (f.val _) c, integral_smul] }
  apply T.mkContinuousOfExistsBound
  obtain ⟨hsmooth, hcompact, _⟩ := (mem_testFunction R).mp f.property
  let s := tsupport (fun h : R.zeroGroup => f.val (h : G))
  let actionOnSupport : s → π.Space →L[ℂ] π.Space := fun h => π.action (h.val : G)
  obtain ⟨bound, hbound⟩ := banach_steinhaus (g := actionOnSupport) (fun x => by
    have hπ : Continuous (fun h : R.zeroGroup => π.action (h : G) x) :=
      π.continuous_action.comp (continuous_subtype_val.prodMk continuous_const)
    obtain ⟨k, hk⟩ := hcompact.exists_bound_of_continuousOn hπ.continuousOn
    exact ⟨k, fun h => hk h.val h.property⟩)
  let bound₀ : ℝ := max bound 0
  have hbound₀ (h : R.zeroGroup) (hh : h ∈ s) : ‖π.action (h : G)‖ ≤ bound₀ :=
    (hbound ⟨h, hh⟩).trans (le_max_left _ _)
  have hf : Continuous (fun h : R.zeroGroup => f.val (h : G)) := by
    let := moduleNormedRing 𝔸
    let := moduleNormedAlgebra 𝔸
    let := R.expChartedSpace
    exact hsmooth.continuous.comp continuous_subtype_val
  have hnorm : Integrable (fun h : R.zeroGroup => ‖f.val (h : G)‖) μ :=
    hf.norm.integrable_of_hasCompactSupport (hcompact.comp_left norm_zero)
  refine ⟨(∫ h : R.zeroGroup, ‖f.val (h : G)‖ ∂μ) * bound₀, fun x => ?_⟩
  change ‖∫ h : R.zeroGroup, f.val (h : G) • π.action (h : G) x ∂μ‖ ≤ _
  calc
    _ ≤ ∫ h : R.zeroGroup, ‖f.val (h : G)‖ * (bound₀ * ‖x‖) ∂μ := by
      apply norm_integral_le_of_norm_le (hnorm.mul_const _)
      filter_upwards with h
      rw [norm_smul]
      by_cases hh : f.val (h : G) = 0
      · simp [hh]
      · have hop := (π.action (h : G)).le_opNorm x
        have hsupport : h ∈ s := subset_tsupport _ hh
        exact mul_le_mul_of_nonneg_left
          (hop.trans (mul_le_mul_of_nonneg_right (hbound₀ h hsupport) (norm_nonneg x)))
          (norm_nonneg _)
    _ = _ := by rw [integral_mul_const, mul_assoc]

/-- The value of the bounded integrated operator is the vectorwise integral. -/
@[simp] theorem integratedOperator_apply (x : π.Space) :
    integratedOperator π μ f x =
      ∫ h : R.zeroGroup, f.val (h : G) • π.action (h : G) x ∂μ :=
  rfl

/-- The bounded integrated operator realizes the defining slice integral. -/
theorem hasIntegratedOperator_integratedOperator :
    HasIntegratedOperator π.action R.zeroGroup μ f (integratedOperator π μ f) :=
  fun x => ⟨integrable_testFunction_action π μ f x, integratedOperator_apply π μ f x⟩

/-- The slice trace predicate tests the bounded integrated operator for trace
class and the prescribed trace. -/
theorem hasTraceOn_iff_integratedOperator (c : ℂ) :
    HasTraceOn π.action R.zeroGroup μ f c ↔
      IsTraceClass (integratedOperator π μ f) ∧ operatorTrace (integratedOperator π μ f) = c := by
  constructor
  · rintro ⟨T, hT, hc, hIntegral⟩
    have he : T = integratedOperator π μ f :=
      ContinuousLinearMap.ext fun x => (hIntegral x).2
    exact he ▸ ⟨hT, hc⟩
  · rintro ⟨hT, hc⟩
    exact ⟨integratedOperator π μ f, hT, hc, hasIntegratedOperator_integratedOperator π μ f⟩

end Slice

end Langlands.RealReductive
