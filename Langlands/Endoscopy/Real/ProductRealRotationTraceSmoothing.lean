import Langlands.Endoscopy.Real.ProductRealRotationTraceAverage
import Langlands.Representation.RealReductive.RegularCharacterTranslation

/-! # The ordinary trace kernel in terms of a smoothed discrete series character -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame

open RealReductive RealReductive.RealReductiveGroup MeasureTheory HilbertSchur
open Analysis.OperatorIdeals
open scoped RealReductive _root_.InnerProductSpace
open EllipticPlanes CM Parameter Weil.Archimedean

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {μ : Measure R.zeroGroup}

section Pairing
variable {π : HilbertRepresentation.{v,w} G} (hu : π.IsUnitary)
  {T : π.Space →L[ℂ] π.Space} (hT : IsTraceClass T)

omit [IsTopologicalGroup G] in
include hu in
private theorem bound_coefficient (g : G) (z x : π.Space) :
    ‖⟪z,π.action g x⟫_ℂ‖ ≤ ‖z‖ * ‖x‖ := by
  have hn : ‖π.action g x‖ = ‖x‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (π.action g x),hu,← norm_eq_sqrt_re_inner]
  exact (norm_inner_le_norm _ _).trans (by rw [hn])

include hu hT in
omit [IsTopologicalGroup G] in
theorem continuous_trace_action :
    Continuous (fun g : G => operatorTrace (π.action g * T)) := by
  obtain ⟨D⟩ := TraceExpansion.nonempty hT
  simp only [ContinuousLinearMap.mul_def,D.trace]
  exact continuous_tsum (fun i => continuous_const.inner
    (π.continuous_action.comp (continuous_id.prodMk continuous_const))) D.summable
    (fun i g => bound_coefficient hu g (D.z i) (D.x i))

include hu hT in
theorem trace_integrated_right [μ.IsHaarMeasure] (f : TestFunction R 1) :
    Integrable (fun y : R.zeroGroup => f.val y * operatorTrace (π.action y * T)) μ ∧
    operatorTrace (T * integratedOperator π μ f) =
      ∫ y : R.zeroGroup, f.val y * operatorTrace (π.action y * T) ∂μ := by
  obtain ⟨D⟩ := TraceExpansion.nonempty hT
  let : Countable D.I := D.countable
  let a (i : D.I) (y : R.zeroGroup) := f.val y * ⟪D.z i,π.action y (D.x i)⟫_ℂ
  have he (i : D.I) (y : R.zeroGroup) : a i y =
      innerSL ℂ (D.z i) (f.val y • π.action y (D.x i)) := by simp [a]
  have hi (i : D.I) : Integrable (a i) μ := by
    rw [funext (he i)]
    exact (innerSL ℂ (D.z i)).integrable_comp (integrable_testFunction_action π μ f _)
  have hf : Integrable (fun y : R.zeroGroup => f.val y) μ := by
    let := moduleNormedRing A
    let := moduleNormedAlgebra A
    let := R.expChartedSpace
    obtain ⟨hs,hc,_⟩ := (mem_testFunction R).mp f.property
    exact (hs.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport hc
  have hs : Summable (fun i => ∫ y, ‖a i y‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun i => ?_) (D.summable.mul_left (∫ y : R.zeroGroup, ‖f.val y‖ ∂μ))
    rw [← integral_mul_const]
    apply integral_mono (hi i).norm (hf.norm.mul_const _)
    intro y
    dsimp only [a]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (bound_coefficient hu _ _ _) (norm_nonneg _)
  have hfun : (fun y : R.zeroGroup => f.val y * operatorTrace (π.action y * T)) =
      fun y => ∑' i, a i y := by
    funext y
    rw [ContinuousLinearMap.mul_def,D.trace,← tsum_mul_left]
  rw [hfun]
  refine ⟨KernelDiagonal.integrable_tsum_of_summable_integral_norm hi hs,?_⟩
  have hc := (operatorTraceCyclicity π.Space π.Space T (integratedOperator π μ f) 1 hT).2.2
  change operatorTrace ((integratedOperator π μ f * T) * 1) =
    operatorTrace (T * (1 * integratedOperator π μ f)) at hc
  rw [mul_one,one_mul] at hc
  rw [← hc,ContinuousLinearMap.mul_def,D.trace,← integral_tsum_of_summable_integral_norm hi hs]
  apply tsum_congr
  intro i
  rw [funext (he i),(innerSL ℂ (D.z i)).integral_comp_comm (integrable_testFunction_action π μ f _),
    integratedOperator_apply]
  rfl
end Pairing

variable {𝔥 : LieSubalgebra ℝ R.lieAlgebra} {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {s : Shape}
  {F : Frame R 𝔥 P s} {m : ℕ} {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}
  {α : ℤˣ →* MulAut G} (ha : Continuous (α (-1) : G → G))
  (X : F.OrientedClasses.{u,v,w} μ φ) (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)

/-- Left translates of the ordinary character paired against a fixed test. -/
def smoothedClassCharacter (X : F.OrientedClasses.{u,v,w} μ φ) (k : TestFunction R 1)
    (z : R.zeroGroup) : ℂ :=
  ∫ x : R.zeroGroup, k.val x * classCharacter X (z * x) ∂μ

variable [μ.IsHaarMeasure]

include hc in
theorem smoothedClassCharacter_spec (k : TestFunction R 1) (z : R.zeroGroup) :
    Integrable (fun x : R.zeroGroup => k.val x * classCharacter X (z * x)) μ ∧
    operatorTrace (X.out.val.action z * integratedOperator X.out.val μ k) =
      smoothedClassCharacter X k z := by
  let π := X.out.val
  let kz := R.leftTranslateTestFunction (connectedRealPointsInnerType A G R hc) z k
  have hΘ := (oriented_discreteTerm X).character
  have he (x : R.zeroGroup) : k.val x * classCharacter X (z * x) =
      kz.val (z * x) * classCharacter X (z * x) := by simp [kz]
  have hi := (measurePreserving_mul_left μ z).integrable_comp_of_integrable
    (hΘ.2.1 _ kz.property)
  constructor
  · rw [funext he]
    exact hi
  have hT : integratedOperator π μ kz = π.action z * integratedOperator π μ k := by
    ext x
    rw [ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_apply,integratedOperator_apply,
      integratedOperator_apply,← (π.action z).integral_comp_comm (integrable_testFunction_action π μ k x),
      ← integral_mul_left_eq_self (μ := μ) (fun y : R.zeroGroup => kz.val y • π.action y x) z]
    apply integral_congr_ae (ae_of_all _ fun y => ?_)
    simp [kz]
  change operatorTrace (π.action z * integratedOperator π μ k) = _
  rw [← hT,((hasTraceOn_iff_integratedOperator π μ kz _).mp (hΘ.2.2 _ kz.property)).2,
    smoothedClassCharacter,funext he]
  exact (integral_mul_left_eq_self (μ := μ) (fun x : R.zeroGroup => kz.val x * classCharacter X x) z).symm

include hc ht in
theorem continuous_smoothedClassCharacter (k : TestFunction R 1) :
    Continuous (smoothedClassCharacter X k) := by
  have hd := oriented_discreteTerm X
  have hT := ((hasTraceOn_iff_integratedOperator X.out.val μ k _).mp (hd.character.2.2 _ k.property)).1
  exact ((continuous_trace_action (hd.unitary (compact_zeroGroup hc ht)) hT).comp
    continuous_subtype_val).congr fun z => (smoothedClassCharacter_spec X hc k z).2

/-- Evaluate the smoothed character on the ordinary product of two elements of the
reflection component, with translating variable `g` and first test variable `y`. -/
def characterKernel (α : ℤˣ →* MulAut G) (X : F.OrientedClasses.{u,v,w} μ φ)
    (h₀ : R.zeroGroup = ⊤) (k : TestFunction R 1) (g y : R.zeroGroup) : ℂ :=
  smoothedClassCharacter X k ((R.fullSliceEquiv h₀).symm (α (-1) (g * y : G) * (g : G)⁻¹))

include hc ht ha in
theorem continuous_characterKernel (k : TestFunction R 1) :
    Continuous (Function.uncurry (characterKernel α X (compact_zeroGroup hc ht) k)) := by
  have hm : Continuous (fun p : R.zeroGroup × R.zeroGroup => (p.1 : G) * (p.2 : G)) :=
    (continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  exact (continuous_smoothedClassCharacter X hc ht k).comp
    ((R.fullSliceEquiv (compact_zeroGroup hc ht)).symm.continuous.comp
      ((ha.comp hm).mul (continuous_subtype_val.comp continuous_fst).inv))

include hc ht in
theorem traceKernel_character (f k : TestFunction R 1) (g : R.zeroGroup) :
    Integrable (fun y : R.zeroGroup => f.val y * characterKernel α X (compact_zeroGroup hc ht) k g y) μ ∧
    traceKernel ha X f k g =
      ∫ y : R.zeroGroup, f.val y * characterKernel α X (compact_zeroGroup hc ht) k g y ∂μ := by
  let π := X.out.val
  let τ := π.comap (α (-1)).toMonoidHom ha
  let B := integratedOperator π μ k
  let a := α (-1)
  let T := π.action (g : G)⁻¹ * B * π.action (a g)
  have hd := oriented_discreteTerm X
  have hu : τ.IsUnitary := fun y => hd.unitary (compact_zeroGroup hc ht) (a y)
  have hB : IsTraceClass B :=
    ((hasTraceOn_iff_integratedOperator π μ k _).mp (hd.character.2.2 _ k.property)).1
  have hT : IsTraceClass T :=
    (operatorTraceCyclicity π.Space π.Space B (π.action (g : G)⁻¹) (π.action (a g)) hB).1
  have he (y : R.zeroGroup) : operatorTrace (τ.action y * T) =
      characterKernel α X (compact_zeroGroup hc ht) k g y := by
    let z := (R.fullSliceEquiv (compact_zeroGroup hc ht)).symm (a (g * y : G) * (g : G)⁻¹)
    change operatorTrace (π.action (a y) * T) = smoothedClassCharacter X k z
    rw [← (smoothedClassCharacter_spec X hc k z).2]
    have hcyc := operatorTraceCyclicity π.Space π.Space B
      (π.action (a y) * π.action (g : G)⁻¹) (π.action (a g)) hB
    have hcyc' := operatorTraceCyclicity π.Space π.Space B (π.action z) 1 hB
    have heq : π.action z = π.action (a g) * (π.action (a y) * π.action (g : G)⁻¹) := by
      change π.action (a (g * y : G) * (g : G)⁻¹) = _
      rw [map_mul,map_mul,map_mul,mul_assoc]
    change operatorTrace (π.action (a y) * (π.action (g : G)⁻¹ * B * π.action (a g))) =
      operatorTrace (π.action z * B)
    rw [← mul_assoc,← mul_assoc]
    refine hcyc.2.2.trans ?_
    change operatorTrace (B * (π.action (a g) * (π.action (a y) * π.action (g : G)⁻¹))) = _
    rw [← heq]
    exact hcyc'.2.2.symm
  have h := trace_integrated_right (π := τ) (μ := μ) hu hT f
  simp_rw [he] at h
  exact h

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
