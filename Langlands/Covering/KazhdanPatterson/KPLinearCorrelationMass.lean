import Langlands.Covering.KazhdanPatterson.KPLinearSpectralMass

noncomputable section

set_option autoImplicit false
open MeasureTheory Set
open scoped InnerProductSpace

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.ArchimedeanGL Langlands.TraceFormula.ArchimedeanUnitary

variable {F : Type*} [Field F] [NumberField F] {n : ℕ}
  [MeasurableSpace (InfiniteAdelicGL F n)] [BorelSpace (InfiniteAdelicGL F n)]
  (μ : Measure (InfiniteAdelicGL F n)) [μ.IsHaarMeasure]

local notation "Test" => SmoothCompactKernel F n

section Coefficients
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (π : InfiniteAdelicGL F n →* (E →L[ℂ] E)) (hπ : IsUnitaryRepresentation π)

private theorem integrated_coeff (v : E) (φ : Test) :
    (∫ g, φ.val.val g * ⟪v, π g v⟫_ℂ ∂μ) = ⟪v, integratedKernel μ π hπ φ v⟫_ℂ := by
  have hc : Continuous (fun g => π g v) := hπ.1.comp (continuous_id.prodMk continuous_const)
  have hi : Integrable (fun g => φ.val.val g • π g v) μ :=
    ((ArchimedeanGL.continuous F n φ.val).smul hc).integrable_of_hasCompactSupport φ.property.smul_right
  rw [integratedKernel_isIntegratedOperator μ π hπ φ v]
  change _ = (innerSL ℂ v) (∫ g, φ.val.val g • π g v ∂μ)
  rw [← (innerSL ℂ v).integral_comp_comm hi]
  simp only [map_smul, innerSL_apply_apply, smul_eq_mul]

/-- The diagonal coefficient of the integrated correlation is the full squared norm. -/
theorem kpArch_correlation_coeff (v : E) (φ : Test) :
    (∫ g, (correlation μ φ).val.val g * ⟪v, π g v⟫_ℂ ∂μ) =
      (‖integratedKernel μ π hπ φ v‖ : ℂ) ^ 2 := by
  rw [integrated_coeff μ π hπ, integrated_correlation μ hπ (integratedKernel_isIntegratedOperator μ π hπ),
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  rfl

include hπ in
theorem kpArch_coeff_sq_le (v : E) (hv : ‖v‖ = 1) (φ : Test) :
    ‖∫ g, φ.val.val g * ⟪v, π g v⟫_ℂ ∂μ‖ ^ 2 ≤
      (∫ g, (correlation μ φ).val.val g * ⟪v, π g v⟫_ℂ ∂μ).re := by
  rw [integrated_coeff μ π hπ, kpArch_correlation_coeff μ π hπ, ← Complex.ofReal_pow, Complex.ofReal_re]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  simpa only [hv, one_mul] using norm_inner_le_norm (𝕜 := ℂ) v (integratedKernel μ π hπ φ v)

end Coefficients

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [FirstCountableTopology X] [LocallyCompactSpace X] [T2Space X] [BorelSpace X]
  (b : X → InfiniteAdelicGL F n → ℂ) (ρ : Measure X) [IsLocallyFiniteMeasure ρ]

/-- Integral of the real part of the transform of the correlation. -/
def kpArchCorrelationMass (φ : Test) : ℂ :=
  ((∫ x, (kpArchTransform μ b (correlation μ φ) x).re ∂ρ : ℝ) : ℂ)

omit [MeasurableSpace X] [T2Space X] [BorelSpace X] in
theorem continuous_kpArchTransform (hb : Continuous (Function.uncurry b)) (φ : Test) :
    Continuous (kpArchTransform μ b φ) := by
  have hc : Continuous (Function.uncurry fun x g => φ.val.val g * b x g) :=
    ((ArchimedeanGL.continuous F n φ.val).comp continuous_snd).mul hb
  have he (x : X) : kpArchTransform μ b φ x =
      ∫ g in tsupport φ.val.val, φ.val.val g * b x g ∂μ := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro g hg
    rw [image_eq_zero_of_notMem_tsupport hg, zero_mul]
  rw [funext he]
  exact continuous_parametric_integral_of_continuous hc φ.property

/-- The scalar estimate for the actual correlation follows from the estimate
for squared coefficients, even when the kernel moves the chosen unit vector. -/
theorem kpArchCorrelationMass_unbounded
    (hb : Continuous (Function.uncurry b)) (h1 : ∀ x, b x 1 = 1)
    (hρ : ∀ B : ℝ, 0 < B → ∃ s : Set X, IsCompact s ∧ B < ρ.real s)
    (hi : ∀ φ : Test, Integrable (fun x => (kpArchTransform μ b (correlation μ φ) x).re) ρ)
    (hpos : ∀ (φ : Test) x, ‖kpArchTransform μ b φ x‖ ^ 2 ≤ (kpArchTransform μ b (correlation μ φ) x).re)
    (R : ℝ) (hR : 0 < R) :
    ∃ φ : Test, R * (∫ g, ‖φ.val.val g‖ ∂μ) ^ 2 < ‖kpArchCorrelationMass μ b ρ φ‖ := by
  have hi' (φ : Test) : Integrable (fun x => ‖kpArchTransform μ b φ x‖ ^ 2) ρ := by
    refine (hi φ).mono' ((continuous_kpArchTransform μ b hb φ).norm.pow 2).aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖kpArchTransform μ b φ x‖))]
      exact hpos φ x
  obtain ⟨φ, hφ⟩ := kpArchSpectralMass_unbounded μ b ρ hb h1 hρ hi' R hR
  refine ⟨φ, hφ.trans_le ?_⟩
  rw [kpArchSpectralMass, kpArchCorrelationMass, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
  exact (integral_mono (hi' φ) (hi φ) (hpos φ)).trans (le_abs_self _)

end Langlands.KazhdanPatterson
