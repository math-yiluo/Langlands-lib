import Langlands.Analysis.FiniteDimensionalKernelOperator

/-! # Continuous operator-valued kernels on a compact probability space -/

noncomputable section

open Function MeasureTheory Set

set_option autoImplicit false

namespace Langlands.Analysis.OperatorIdeals

variable {X E : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (μ : Measure X) [IsProbabilityMeasure μ] (B : C(X × X, E →L[ℂ] E))

private theorem continuous_integral_operatorKernel (v : Lp E 2 μ) :
    Continuous (fun x => ∫ y, B (x, y) (v y) ∂μ) := by
  let ev := (ContinuousLinearMap.id ℂ (E →L[ℂ] E)).flip
  apply continuousOn_univ.mp
  refine continuousOn_integral_bilinear_of_locally_integrable_of_compact_support
    (μ := μ) ev (k := univ) (f := fun x y => B (x, y)) isCompact_univ
    B.continuous.continuousOn (fun _ _ _ hy => (hy (mem_univ _)).elim) ?_
  exact ((Lp.memLp v).integrable (by norm_num)).integrableOn

omit [TopologicalSpace X] [CompactSpace X] [BorelSpace X]
  [InnerProductSpace ℂ E] [CompleteSpace E] in
private theorem integral_norm_apply_le (v : Lp E 2 μ) : (∫ y, ‖v y‖ ∂μ) ≤ ‖v‖ := by
  have hv := (Lp.memLp v).integrable (by norm_num)
  have h := eLpNorm_le_eLpNorm_of_exponent_le (f := (v : X → E))
    (by norm_num : (1 : ENNReal) ≤ 2) (μ := μ)
  rw [eLpNorm_one_eq_lintegral_enorm hv.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_enorm hv] at h
  rw [Lp.norm_def]
  exact (ENNReal.toReal_ofReal (integral_nonneg (fun _ => norm_nonneg _))).symm.trans_le
    (ENNReal.toReal_mono (Lp.eLpNorm_ne_top v) h)

/-- Integrating a continuous operator-valued kernel against an `L²` vector
gives a continuous output profile. -/
def continuousOperatorKernelProfile : Lp E 2 μ →L[ℂ] C(X, E) :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨_, continuous_integral_operatorKernel μ B v⟩
      map_add' := fun v w => by
        apply ContinuousMap.ext
        intro x
        change (∫ y, B (x, y) ((v + w) y) ∂μ) =
          (∫ y, B (x, y) (v y) ∂μ) + (∫ y, B (x, y) (w y) ∂μ)
        rw [← integral_add (integrable_continuousKernel_apply μ B v x)
          (integrable_continuousKernel_apply μ B w x)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add v w] with y hy
        rw [hy, Pi.add_apply, map_add]
      map_smul' := fun c v => by
        apply ContinuousMap.ext
        intro x
        change (∫ y, B (x, y) ((c • v) y) ∂μ) =
          c • ∫ y, B (x, y) (v y) ∂μ
        rw [← integral_smul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c v] with y hy
        rw [hy, Pi.smul_apply, map_smul] }
    ‖B‖ (fun v => by
      apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg B) (norm_nonneg v))).mpr
      intro x
      change ‖∫ y, B (x, y) (v y) ∂μ‖ ≤ ‖B‖ * ‖v‖
      calc
        _ ≤ ∫ y, ‖B (x, y) (v y)‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ y, ‖B‖ * ‖v y‖ ∂μ := by
          refine integral_mono (integrable_continuousKernel_apply μ B v x).norm
            (((Lp.memLp v).integrable (by norm_num)).norm.const_mul ‖B‖) ?_
          exact fun y => (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (B.norm_coe_le_norm (x, y)) (norm_nonneg _))
        _ ≤ _ := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (integral_norm_apply_le μ v) (norm_nonneg B))

@[simp]
theorem continuousOperatorKernelProfile_apply (v : Lp E 2 μ) (x : X) :
    continuousOperatorKernelProfile μ B v x = ∫ y, B (x, y) (v y) ∂μ :=
  rfl

variable [SecondCountableTopologyEither X E]

/-- The operator on `L²` given by taking the class of the continuous profile. -/
def continuousOperatorKernel : Lp E 2 μ →L[ℂ] Lp E 2 μ :=
  (ContinuousMap.toLp 2 μ ℂ).comp (continuousOperatorKernelProfile μ B)

theorem continuousOperatorKernel_ae_apply (v : Lp E 2 μ) :
    (continuousOperatorKernel μ B v : X → E) =ᵐ[μ] fun x => ∫ y, B (x, y) (v y) ∂μ :=
  ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℂ) (continuousOperatorKernelProfile μ B v)

end Langlands.Analysis.OperatorIdeals
