import Langlands.Analysis.ContinuousOperatorKernel
import Langlands.Analysis.HilbertSchmidtIdealProof
import Langlands.Analysis.HilbertSchmidtProductTraceProof

/-! # Hilbert–Schmidt bounds for continuous operator-valued kernels -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.Analysis.OperatorIdeals

variable {X E H : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (μ : Measure X) [IsProbabilityMeasure μ] (B : C(X × X, E →L[ℂ] E))

/-- Evaluating the continuous output profile at one point gives the operator
of integration against that row of the kernel. -/
def continuousOperatorKernelRow (x : X) : Lp E 2 μ →L[ℂ] E :=
  (ContinuousMap.evalCLM (R := ℂ) x).comp (continuousOperatorKernelProfile μ B)

theorem continuousOperatorKernelRow_apply (x : X) (v : Lp E 2 μ) :
    continuousOperatorKernelRow μ B x v = ∫ y, B (x, y) (v y) ∂μ :=
  rfl

/-- The pointwise adjoints of a kernel row, applied to a fixed vector. -/
def continuousOperatorKernelAdjointProfile (x : X) (a : E) : C(X, E) :=
  ⟨fun y => (B (x, y)).adjoint a,
    (ContinuousLinearMap.adjoint.continuous.comp
      (B.continuous.comp (continuous_const.prodMk continuous_id))).clm_apply continuous_const⟩

variable [SecondCountableTopologyEither X E]

theorem continuousOperatorKernelRow_adjoint (x : X) (a : E) :
    (continuousOperatorKernelRow μ B x).adjoint a =
      ContinuousMap.toLp 2 μ ℂ (continuousOperatorKernelAdjointProfile B x a) := by
  let r := continuousOperatorKernelAdjointProfile B x a
  apply ext_inner_right ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left, continuousOperatorKernelRow_apply, L2.inner_def]
  change (innerSL ℂ a) (∫ y, B (x, y) (v y) ∂μ) = _
  rw [← (innerSL ℂ a).integral_comp_comm (integrable_continuousKernel_apply μ B v x)]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℂ) r] with y hy
  change ⟪a, B (x, y) (v y)⟫_ℂ = ⟪ContinuousMap.toLp 2 μ ℂ r y, v y⟫_ℂ
  rw [hy, ← ContinuousLinearMap.adjoint_inner_left (B (x, y))]
  rfl

omit [TopologicalSpace X] [CompactSpace X] [BorelSpace X]
  [CompleteSpace E] [IsProbabilityMeasure μ] [SecondCountableTopologyEither X E] in
private theorem l2_norm_sq_integral (v : Lp E 2 μ) :
    ‖v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂μ := by
  rw [@norm_sq_eq_re_inner ℂ, L2.inner_def]
  change Complex.reCLM (∫ x, ⟪v x, v x⟫_ℂ ∂μ) = _
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner v v)]
  congr 1
  funext x
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) (v x)).symm

omit [TopologicalSpace X] [CompactSpace X] [BorelSpace X]
  [CompleteSpace E] [SecondCountableTopologyEither X E] in
private theorem l2_basis_sum_bound {ι : Type*} (b : HilbertBasis ι ℂ H)
    (A : H →L[ℂ] Lp E 2 μ) (k : X → H →L[ℂ] E) (C : ℝ)
    (hrep : ∀ v, (A v : X → E) =ᵐ[μ] fun x => k x v)
    (hbound : ∀ᵐ x ∂μ, ∀ s : Finset ι, ∑ i ∈ s, ‖k x (b i)‖ ^ 2 ≤ C) :
    Summable (fun i => ‖A (b i)‖ ^ 2) ∧ (∑' i, ‖A (b i)‖ ^ 2) ≤ C := by
  have hint (i : ι) : Integrable (fun x => ‖A (b i) x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (A (b i)))).mp
      (Lp.memLp (A (b i)))
  have hsum (s : Finset ι) : ∑ i ∈ s, ‖A (b i)‖ ^ 2 ≤ C := by
    calc
      ∑ i ∈ s, ‖A (b i)‖ ^ 2 = ∫ x, ∑ i ∈ s, ‖A (b i) x‖ ^ 2 ∂μ := by
        simp_rw [l2_norm_sq_integral μ]
        exact (integral_finsetSum s (fun i _ => hint i)).symm
      _ ≤ ∫ _ : X, C ∂μ := by
        apply integral_mono_ae (integrable_finsetSum s (fun i _ => hint i)) (integrable_const C)
        have h := (Filter.eventually_all_finset s).2 (fun i _ => hrep (b i))
        filter_upwards [h, hbound] with x hx hC
        exact (Finset.sum_congr rfl fun i hi => by rw [hx i hi]).le.trans (hC s)
      _ = C := by simp
  exact ⟨summable_of_sum_le (fun _ => sq_nonneg _) hsum,
    Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) hsum⟩

theorem traceIn_adjoint_comp_re {D F ι : Type*}
    [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (A : D →L[ℂ] F) (b : HilbertBasis ι ℂ D) :
    (traceIn b (A.adjoint.comp A)).re = ∑' i, ‖A (b i)‖ ^ 2 := by
  have h (i : ι) :
      ⟪b i, (A.adjoint.comp A) (b i)⟫_ℂ = ((‖A (b i)‖ ^ 2 : ℝ) : ℂ) := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K (A (b i))
  simp only [traceIn, h]
  rw [← Complex.ofReal_tsum, Complex.ofReal_re]

/-- A uniform square-sum bound for the adjoint kernel entries bounds the
Hilbert–Schmidt basis sum of the integral operator on `L²`. -/
theorem isHilbertSchmidt_continuousOperatorKernel
    (s : Set E) (b : HilbertBasis s ℂ E) (C : ℝ)
    (hB : ∀ x y, ∀ t : Finset s, ∑ i ∈ t, ‖(B (x, y)).adjoint (b i)‖ ^ 2 ≤ C) :
    IsHilbertSchmidt (continuousOperatorKernel μ B) := by
  let row := continuousOperatorKernelRow μ B
  obtain ⟨j, d, _⟩ := exists_hilbertBasis ℂ (Lp E 2 μ)
  have hrow (x : X) (t : Finset j) : ∑ i ∈ t, ‖row x (d i)‖ ^ 2 ≤ C := by
    let A := row x
    have hrep (a : E) : (A.adjoint a : X → E) =ᵐ[μ] fun y => (B (x, y)).adjoint a := by
      rw [continuousOperatorKernelRow_adjoint μ B x a]
      exact ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℂ)
        (continuousOperatorKernelAdjointProfile B x a)
    obtain ⟨hs, hle⟩ := l2_basis_sum_bound μ b A.adjoint (fun y => (B (x, y)).adjoint) C
      hrep (Filter.Eventually.of_forall (hB x))
    have hAadj : IsHilbertSchmidt A.adjoint := ⟨s, b, hs⟩
    have hA : IsHilbertSchmidt A := (isHilbertSchmidt_adjoint_iff A).mpr hAadj
    have htr := (hilbertSchmidtProductTrace _ _ _ _ A A.adjoint d b hA hAadj).2.2
    obtain ⟨j', d', hd'⟩ := hA
    have hd := ((hilbertSchmidtBasisIndependence _ _ j' j A d' d).1).mp hd'
    have hcomp := traceIn_adjoint_comp_re A.adjoint b
    rw [ContinuousLinearMap.adjoint_adjoint] at hcomp
    calc
      ∑ i ∈ t, ‖row x (d i)‖ ^ 2 ≤ ∑' i, ‖A (d i)‖ ^ 2 :=
        hd.sum_le_tsum _ (fun _ _ => sq_nonneg _)
      _ = (traceIn d (A.adjoint.comp A)).re := (traceIn_adjoint_comp_re A d).symm
      _ = ∑' i, ‖A.adjoint (b i)‖ ^ 2 := by rw [htr, hcomp]
      _ ≤ C := hle
  exact ⟨j, d, (l2_basis_sum_bound μ d (continuousOperatorKernel μ B) row C
    (continuousOperatorKernel_ae_apply μ B) (Filter.Eventually.of_forall hrow)).1⟩

end Langlands.Analysis.OperatorIdeals
