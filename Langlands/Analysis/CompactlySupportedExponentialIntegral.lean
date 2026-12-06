import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Entire exponential integrals on compact support

On the compact support of the amplitude, the exponential parameter is the
exponential of a continuous linear map into a commutative Banach algebra.
Integrating against the amplitude is continuous linear on this algebra.
-/

namespace Langlands.Analysis

open MeasureTheory Set
open scoped BigOperators

variable {X V : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup V] [NormedSpace ℂ V]

section Compact

variable [CompactSpace X] (μ : Measure X) [IsFiniteMeasure μ]

private theorem integrable_weight (a : C(X, V)) (b : C(X, ℂ)) :
    Integrable (fun x => b x • a x) μ :=
  (b.continuous.smul a.continuous).integrable_of_hasCompactSupport
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))

private noncomputable def integrateContinuousWeight (a : C(X, V)) : C(X, ℂ) →L[ℂ] V :=
  LinearMap.mkContinuous
    { toFun := fun b => ∫ x, b x • a x ∂μ
      map_add' := fun b c => by
        simpa only [ContinuousMap.add_apply, add_smul] using
          integral_add (integrable_weight μ a b) (integrable_weight μ a c)
      map_smul' := fun c b => by
        simp only [RingHom.id_apply, ContinuousMap.smul_apply, smul_eq_mul, ← smul_smul,
          integral_smul] }
    (‖a‖ * μ.real univ) (fun b => by
      rw [mul_comm (‖a‖ * μ.real univ), ← mul_assoc]
      apply norm_integral_le_of_norm_le_const
      exact Filter.Eventually.of_forall fun x => by
        rw [norm_smul]
        exact mul_le_mul (b.norm_coe_le_norm x) (a.norm_coe_le_norm x) (norm_nonneg _)
          (norm_nonneg _))

variable {d : ℕ}

private noncomputable def exponentialLinear (q : Fin d → C(X, ℂ)) :
    (Fin d → ℂ) →L[ℂ] C(X, ℂ) :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (q i)

omit [MeasurableSpace X] [BorelSpace X] in
private theorem exponentialLinear_apply (q : Fin d → C(X, ℂ)) (z : Fin d → ℂ) (x : X) :
    exponentialLinear q z x = ∑ i, z i * q i x := by
  simp [exponentialLinear, ContinuousMap.sum_apply, smul_eq_mul]

private theorem differentiable_integral_exp_smul_of_compact (q : Fin d → C(X, ℂ))
    (a : C(X, V)) :
    Differentiable ℂ (fun z : Fin d → ℂ => ∫ x, Complex.exp (∑ i, z i * q i x) • a x ∂μ) := by
  intro z
  have hexp : AnalyticAt ℂ (fun w => NormedSpace.exp (exponentialLinear q w)) z :=
    (NormedSpace.exp_analytic (𝕂 := ℂ) (exponentialLinear q z)).comp
      ((exponentialLinear q).analyticAt z)
  have h : AnalyticAt ℂ
      (fun z => integrateContinuousWeight μ a (NormedSpace.exp (exponentialLinear q z))) z :=
    ((integrateContinuousWeight μ a).analyticAt _).comp hexp
  convert h.differentiableAt using 1
  ext w
  change (∫ x, Complex.exp (∑ i, w i * q i x) • a x ∂μ) =
    ∫ x, NormedSpace.exp (exponentialLinear q w) x • a x ∂μ
  congr 1
  funext x
  congr 1
  rw [← exponentialLinear_apply, Complex.exp_eq_exp_ℂ]
  exact (NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ x)
    (continuous_eval_const x) (exponentialLinear q w)).symm

end Compact

/-- The exponential integral with coordinates `q` and amplitude `a`. -/
noncomputable def exponentialIntegral {d : ℕ} (μ : Measure X) (q : Fin d → C(X, ℂ))
    (a : C(X, V)) (z : Fin d → ℂ) : V :=
  ∫ x, Complex.exp (∑ i, z i * q i x) • a x ∂μ

/-- The exponential integral of a continuous compactly supported amplitude is entire. -/
theorem differentiable_exponentialIntegral {d : ℕ} (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (q : Fin d → C(X, ℂ)) (a : C(X, V)) (ha : HasCompactSupport a) :
    Differentiable ℂ (exponentialIntegral μ q a) := by
  let S := tsupport a
  let : CompactSpace S := isCompact_iff_compactSpace.mp ha
  let ν : Measure S := μ.comap Subtype.val
  have hS : MeasurableSet S := (isClosed_tsupport _).measurableSet
  let : IsFiniteMeasure ν := ⟨by
    rw [comap_subtype_coe_apply hS, image_univ, Subtype.range_coe]
    exact ha.measure_lt_top⟩
  have he (z : Fin d → ℂ) : exponentialIntegral μ q a z =
      ∫ x : S, Complex.exp (∑ i, z i * (q i).restrict S x) • a.restrict S x ∂ν := by
    change (∫ x, Complex.exp (∑ i, z i * q i x) • a x ∂μ) =
      ∫ x : S, Complex.exp (∑ i, z i * q i x) • a x ∂(μ.comap Subtype.val)
    rw [integral_subtype_comap hS (fun x => Complex.exp (∑ i, z i * q i x) • a x)]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport hx, smul_zero]
  rw [funext he]
  exact differentiable_integral_exp_smul_of_compact ν (fun i => (q i).restrict S) (a.restrict S)

end Langlands.Analysis
