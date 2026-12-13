import Langlands.Representation.RealReductive.ZeroGroupLeftSmoothing
import Langlands.Representation.RealReductive.ParabolicLineEstimates
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Kernel differentiation on the zero group -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set Langlands.LinearLieGroup
open scoped ContDiff Langlands.RealReductive Pointwise Topology

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

local notation "j" => R.zeroGroupToAlgebra

/-- A smooth kernel whose ambient support meets the zero group in a compact set. -/
def IsZeroKernel (ψ : A → ℝ) : Prop := ContDiff ℝ ∞ ψ ∧ IsCompact (j ⁻¹' tsupport ψ)

variable {R} {ψ : A → ℝ} {f : R.zeroGroup → ℂ}

theorem IsZeroKernel.leftDeriv (h : R.IsZeroKernel ψ) (X : A) :
    R.IsZeroKernel (leftKernelDerivative X ψ) :=
  ⟨contDiff_leftKernelDerivative h.1 X, h.2.of_isClosed_subset
    ((isClosed_tsupport _).preimage R.continuous_zeroGroupToAlgebra)
    (preimage_mono (tsupport_leftKernelDerivative_subset X ψ))⟩

theorem IsZeroKernel.continuous (h : R.IsZeroKernel ψ) : Continuous (fun y => (ψ (j y) : ℂ)) :=
  Complex.continuous_ofReal.comp (h.1.continuous.comp R.continuous_zeroGroupToAlgebra)

theorem IsZeroKernel.compact (h : R.IsZeroKernel ψ) :
    HasCompactSupport (fun y => (ψ (j y) : ℂ)) := by
  let := R.t2Space
  refine HasCompactSupport.intro h.2 fun y hy => ?_
  simp [image_eq_zero_of_notMem_tsupport (show j y ∉ tsupport ψ from hy)]

variable (μ : Measure R.zeroGroup)

/-- A weighted right average using the restriction of an ambient kernel. -/
def zeroAverage (f : R.zeroGroup → ℂ) (ψ : A → ℝ) (g : R.zeroGroup) : ℂ :=
  ∫ y, (ψ (j y) : ℂ) * f (g * y) ∂μ

variable [μ.IsHaarMeasure]

private theorem along_exp_kernel (hψ : R.IsZeroKernel ψ) (X : R.lieAlgebra)
    (hX : X ∈ R.lieZeroGroup) (s : ℝ) (y : R.zeroGroup) :
    let a (t : ℝ) : R.zeroGroup := ⟨R.exp (t • X), hX t⟩
    HasDerivAt (fun t : ℝ => (ψ (j ((a t)⁻¹ * y)) : ℂ))
      (leftKernelDerivative (-(X : A)) ψ (j ((a s)⁻¹ * y)) : ℂ) s := by
  intro a
  have he (t : ℝ) : j ((a t)⁻¹ * y) = NormedSpace.exp (t • -(X : A)) * j y := by
    rw [map_mul]
    congr 1
    change (R.toUnits (R.exp (t • X))⁻¹ : A) = _
    rw [← R.exp_neg, R.coe_toUnits_exp, Submodule.coe_neg, Submodule.coe_smul, smul_neg]
  simp only [he]
  have hd := (hasDerivAt_exp_smul_const' (-(X : A)) s).mul_const (j y)
  have h := (hψ.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hd
  simpa only [Function.comp_def, leftKernelDerivative, mul_assoc] using h.ofReal_comp

private theorem kernelDeriv_integral {Z : Type v} [TopologicalSpace Z] [T2Space Z]
    [MeasurableSpace Z] [BorelSpace Z] {ν : Measure Z} [IsFiniteMeasureOnCompacts ν]
    {F F' : ℝ → Z → ℂ} (h : Continuous (Function.uncurry F)) (h' : Continuous (Function.uncurry F'))
    (hi : HasCompactSupport (F 0)) {K : Set Z} (hK : IsCompact K)
    (hs : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ y ∉ K, F' s y = 0)
    (hd : ∀ y s, HasDerivAt (fun t => F t y) (F' s y) s) :
    HasDerivAt (fun s => ∫ y, F s y ∂ν) (∫ y, F' 0 y ∂ν) 0 := by
  have hc (s : ℝ) : Continuous (F s) := h.comp (continuous_const.prodMk continuous_id)
  have hc' : Continuous (F' 0) := h'.comp (continuous_const.prodMk continuous_id)
  have hU : IsCompact (Icc (-1 : ℝ) 1) := isCompact_Icc
  obtain ⟨C,hC⟩ := (hU.prod hK).exists_bound_of_continuousOn h'.continuousOn
  have hb (y : Z) (s : ℝ) (hu : s ∈ Icc (-1 : ℝ) 1) :
      ‖F' s y‖ ≤ K.indicator (fun _ => C) y := by
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy]
      exact hC (s,y) ⟨hu,hy⟩
    simp [hs s hu y hy, indicator_of_notMem hy]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν)
    (F := F) (F' := F') (bound := K.indicator (fun _ => C)) (x₀ := 0)
    (show Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) from Icc_mem_nhds (by norm_num) (by norm_num))
    (Eventually.of_forall fun s => (hc s).aestronglyMeasurable)
    ((hc 0).integrable_of_hasCompactSupport hi) hc'.aestronglyMeasurable (Eventually.of_forall hb)
    ((integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet)
    (Eventually.of_forall fun y s _ => hd y s)).2

/-- Moving a right derivative to the averaging kernel by left invariance. -/
theorem hasDerivAt_zeroAverage (hf : Continuous f) (hψ : R.IsZeroKernel ψ) (g : R.zeroGroup)
    (X : R.lieAlgebra) (hX : X ∈ R.lieZeroGroup) :
    HasDerivAt (fun t : ℝ => zeroAverage μ f ψ (g * ⟨R.exp (t • X), hX t⟩))
      (zeroAverage μ f (leftKernelDerivative (-(X : A)) ψ) g) 0 := by
  let := R.t2Space
  let := R.secondCountableTopology_zeroGroup
  let a (t : ℝ) : R.zeroGroup := ⟨R.exp (t • X), hX t⟩
  have ha : Continuous a := (R.continuous_exp.comp
    (continuous_id.smul continuous_const)).subtype_mk _
  have ha0 : a 0 = 1 := Subtype.ext (by change R.exp ((0 : ℝ) • X) = 1; simp)
  let U := Icc (-1 : ℝ) 1
  have hU : IsCompact U := isCompact_Icc
  let K := (a '' U) * (j ⁻¹' tsupport ψ)
  have hK : IsCompact K := (hU.image ha).mul hψ.2
  let φ := leftKernelDerivative (-(X : A)) ψ
  have hφ := hψ.leftDeriv (-(X : A))
  let F (k : A → ℝ) (s : ℝ) (y : R.zeroGroup) := (k (j ((a s)⁻¹ * y)) : ℂ) * f (g * y)
  have hc {k : A → ℝ} (hk : R.IsZeroKernel k) : Continuous (Function.uncurry (F k)) :=
    (hk.continuous.comp ((ha.comp continuous_fst).inv.mul continuous_snd)).mul
      (hf.comp (continuous_const.mul continuous_snd))
  have hs (s : ℝ) (hu : s ∈ U) (y : R.zeroGroup) (hy : y ∉ K) : F φ s y = 0 := by
    have hn : j ((a s)⁻¹ * y) ∉ tsupport φ := fun h => hy
      ⟨a s, mem_image_of_mem a hu, (a s)⁻¹ * y, tsupport_leftKernelDerivative_subset _ _ h,
        mul_inv_cancel_left _ _⟩
    simp only [F, image_eq_zero_of_notMem_tsupport hn, Complex.ofReal_zero, zero_mul]
  have hi : HasCompactSupport (F ψ 0) := by
    simp only [F, ha0, inv_one, one_mul]
    exact hψ.compact.mul_right (f' := fun y => f (g * y))
  have hd := kernelDeriv_integral (ν := μ) (F := F ψ) (F' := F φ) (hc hψ) (hc hφ) hi hK hs
    (fun y s => (along_exp_kernel hψ X hX s y).mul_const (f (g * y)))
  have he (s : ℝ) : zeroAverage μ f ψ (g * a s) = ∫ y, F ψ s y ∂μ := by
    rw [← integral_mul_left_eq_self (F ψ s) (a s)]
    simp only [zeroAverage, F, inv_mul_cancel_left, mul_assoc]
  change HasDerivAt (fun t => zeroAverage μ f ψ (g * a t)) _ _
  simp_rw [he]
  simpa only [F, ha0, inv_one, one_mul, φ, zeroAverage] using hd

variable {d : R.IwasawaCoordinates}

theorem RapidXiDecay.zeroAverage_bound (hI : R.IsInnerType) (hb : RapidXiDecay d f)
    (hψ : R.IsZeroKernel ψ) : RapidXiDecay d (zeroAverage μ f ψ) := by
  intro r _
  obtain ⟨B,hB,h⟩ := hb.compact_bound hI r (isCompact_singleton (x := (1 : G)))
    (hψ.2.image (continuous_subtype_val : Continuous (fun y : R.zeroGroup => (y : G))))
  let w (y : R.zeroGroup) := ‖(ψ (j y) : ℂ)‖
  have hi : Integrable w μ := (hψ.continuous.integrable_of_hasCompactSupport hψ.compact).norm
  refine ⟨(∫ y, w y ∂μ) * B, mul_nonneg (integral_nonneg (fun _ => norm_nonneg _)) hB, fun g => ?_⟩
  change ‖∫ y, (ψ (j y) : ℂ) * f (g * y) ∂μ‖ ≤ _ * B * xiDecayWeight d r g
  rw [mul_assoc, ← integral_mul_const]
  apply norm_integral_le_of_norm_le (hi.mul_const _)
  refine Eventually.of_forall fun y => ?_
  rw [norm_mul]
  by_cases hy : j y ∈ tsupport ψ
  · apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact h g (g * y) (mem_singleton (1 : G)) (mem_image_of_mem _ (show y ∈ j ⁻¹' tsupport ψ from hy))
      (by rw [one_mul]; rfl)
  · simp [w, image_eq_zero_of_notMem_tsupport hy]

/-- The linear space generated by compact smoothing of a fixed function. -/
def zeroAverageSpan (f : R.zeroGroup → ℂ) : Submodule ℂ (R.zeroGroup → ℂ) :=
  Submodule.span ℂ {k | ∃ ψ, R.IsZeroKernel ψ ∧ k = zeroAverage μ f ψ}

/-- The span has rapid decay and is closed under right differentiation. -/
theorem zeroAverageSpan_facts (hI : R.IsInnerType) (hf : Continuous f) (hb : RapidXiDecay d f)
    {k : R.zeroGroup → ℂ} (hk : k ∈ zeroAverageSpan μ f)
    (X : R.lieAlgebra) (hX : X ∈ R.lieZeroGroup) :
    RapidXiDecay d k ∧ ∃ l ∈ zeroAverageSpan μ f, ∀ g : R.zeroGroup,
      HasDerivAt (fun t : ℝ => k (g * ⟨R.exp (t • X), hX t⟩)) (l g) 0 := by
  induction hk using Submodule.span_induction with
  | mem k hk =>
    obtain ⟨ψ,hψ,rfl⟩ := hk
    exact ⟨hb.zeroAverage_bound μ hI hψ, _,
      Submodule.subset_span ⟨_, hψ.leftDeriv (-(X : A)), rfl⟩,
      fun g => hasDerivAt_zeroAverage μ hf hψ g X hX⟩
  | zero =>
    refine ⟨fun _ _ => ⟨0, le_rfl, fun _ => by simp⟩, 0, Submodule.zero_mem _, fun g => ?_⟩
    exact hasDerivAt_const _ (0 : ℂ)
  | add k l _ _ hk hl =>
    obtain ⟨k',hk',hdk⟩ := hk.2
    obtain ⟨l',hl',hdl⟩ := hl.2
    refine ⟨?_, k' + l', Submodule.add_mem _ hk' hl', fun g => (hdk g).add (hdl g)⟩
    intro r hr
    obtain ⟨B,hB,hkB⟩ := hk.1 r hr
    obtain ⟨C,hC,hlC⟩ := hl.1 r hr
    exact ⟨B+C, add_nonneg hB hC, fun g => by
      rw [add_mul]; exact (norm_add_le _ _).trans (add_le_add (hkB g) (hlC g))⟩
  | smul c k _ hk =>
    obtain ⟨k',hk',hdk⟩ := hk.2
    refine ⟨?_, c • k', Submodule.smul_mem _ c hk', fun g => (hdk g).const_smul c⟩
    intro r hr
    obtain ⟨B,hB,hkB⟩ := hk.1 r hr
    exact ⟨‖c‖*B, mul_nonneg (norm_nonneg _) hB, fun g => by
      rw [Pi.smul_apply, norm_smul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hkB g) (norm_nonneg _)⟩

end Langlands.RealReductive.RealReductiveGroup
