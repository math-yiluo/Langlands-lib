import Batteries.Tactic.OpenPrivate
import Langlands.Analysis.TraceClassKernelDiagonalProof

/-! # Integrals of Hilbert-space kernel expansions -/

noncomputable section

open MeasureTheory Filter
open scoped ComplexConjugate

namespace Langlands.Analysis.OperatorIdeals

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X}

namespace KernelDiagonal

open private tsum_lintegral_enorm_ne_top from Langlands.Analysis.TraceClassKernelDiagonalCore

variable {E : Type*} [NormedAddCommGroup E] {f : ι → X → E} [Countable ι]

/-- Summable integrals of the norms imply pointwise absolute summability almost everywhere. -/
lemma ae_summable_norm_of_summable_integral_norm (hf : ∀ i, Integrable (f i) μ)
    (hs : Summable fun i => ∫ x, ‖f i x‖ ∂μ) : ∀ᵐ x ∂μ, Summable fun i => ‖f i x‖ := by
  have hm (i : ι) := (hf i).aestronglyMeasurable.enorm
  have ht := ae_lt_top' (AEMeasurable.tsum hm) (by
    rw [lintegral_tsum hm]
    exact tsum_lintegral_enorm_ne_top hf hs)
  exact ht.mono fun _ hx => tsum_enorm_ne_top_iff_summable_norm.1 hx.ne

end KernelDiagonal

/-- The square of the norm in Hilbert-valued `L²` is the integral of the squared pointwise norm. -/
lemma integral_sq_norm_L2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (f : Lp E 2 μ) : (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner f f)]
  simp only [← norm_sq_eq_re_inner (𝕜 := ℂ)]

/-- A rank-one expansion computes the integral of the scalar kernel over a measurable square. -/
lemma integral_square_eq_tsum_of_expansion [SigmaFinite μ] {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    {K : X → X → ℂ} {a b : ι → Lp ℂ 2 μ}
    (hK : MemLp (Function.uncurry K) 2 (μ.prod μ))
    (hTK : ∀ φ : Lp ℂ 2 μ, (T φ : X → ℂ) =ᵐ[μ] fun x => ∫ y, K x y * φ y ∂μ)
    (hT : ∀ φ : Lp ℂ 2 μ, HasSum (fun i => inner ℂ (b i) φ • a i) (T φ))
    {A : Set X} (hA : MeasurableSet A) (hμA : μ A ≠ ⊤) :
    ∫ p in A ×ˢ A, Function.uncurry K p ∂(μ.prod μ) =
      ∑' i, (∫ y in A, a i y ∂μ) * conj (∫ y in A, b i y ∂μ) := by
  let φ := indicatorConstLp 2 hA hμA (1 : ℂ)
  have hφ : (φ : X → ℂ) =ᵐ[μ] A.indicator (fun _ => 1) := indicatorConstLp_coeFn
  have hpair (f : Lp ℂ 2 μ) : inner ℂ φ f = ∫ x in A, f x ∂μ :=
    L2.inner_indicatorConstLp_one hA hμA f
  let _ : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.2 hμA
  have hIK : IntegrableOn (Function.uncurry K) (A ×ˢ A) (μ.prod μ) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact (hK.mono_measure (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)).integrable
      (by norm_num)
  calc
    _ = ∫ x in A, ∫ y in A, K x y ∂μ ∂μ := setIntegral_prod _ hIK
    _ = inner ℂ φ (T φ) := by
      rw [hpair]
      symm
      apply integral_congr_ae
      refine ae_restrict_of_ae ?_
      filter_upwards [hTK φ] with x hx
      rw [hx, ← integral_indicator hA]
      apply integral_congr_ae
      filter_upwards [hφ] with y hy
      by_cases h : y ∈ A <;> simp [hy, h]
    _ = _ := by
      have hv := (innerSL ℂ φ).hasSum (hT φ)
      change innerSL ℂ φ (T φ) = _
      rw [← hv.tsum_eq]
      apply tsum_congr
      intro i
      rw [innerSL_apply_apply, inner_smul_right, hpair, ← inner_conj_symm (𝕜 := ℂ) (b i) φ,
        hpair, mul_comm]

end Langlands.Analysis.OperatorIdeals
