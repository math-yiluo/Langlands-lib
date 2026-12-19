import Langlands.Analysis.ContinuousOperatorKernelHilbertSchmidt

/-! # Quantitative estimates for operator-valued kernels -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open MeasureTheory Filter
open scoped InnerProductSpace

namespace Langlands.Analysis.OperatorIdeals

variable {X E H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (μ : Measure X)

/-- A vector-valued evaluation criterion. The bound may depend on the
output variable and only needs to hold for each finite sum almost everywhere. -/
theorem l2_operator_basis_bound {ι : Type*} (d : HilbertBasis ι ℂ H)
    (A : H →L[ℂ] Lp E 2 μ) (k : X → H →L[ℂ] E) {g : X → ℝ} (hg : Integrable g μ)
    (hk : ∀ v, (A v : X → E) =ᵐ[μ] fun x => k x v)
    (hb : ∀ s : Finset ι, ∀ᵐ x ∂μ, ∑ i ∈ s, ‖k x (d i)‖ ^ 2 ≤ g x) :
    Summable (fun i => ‖A (d i)‖ ^ 2) ∧ (∑' i, ‖A (d i)‖ ^ 2) ≤ ∫ x, g x ∂μ := by
  have he (v : Lp E 2 μ) : ‖v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂μ := by
    rw [@norm_sq_eq_re_inner ℂ, L2.inner_def, ← integral_re (L2.integrable_inner v v)]
    simp only [← norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hi (i : ι) : Integrable (fun x => ‖A (d i) x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  have hf (s : Finset ι) : ∑ i ∈ s, ‖A (d i)‖ ^ 2 ≤ ∫ x, g x ∂μ := by
    simp_rw [he]
    rw [← integral_finsetSum s (fun i _ => hi i)]
    apply integral_mono_ae (integrable_finsetSum s (fun i _ => hi i)) hg
    filter_upwards [hb s, (eventually_all_finset s).mpr fun i _ => hk (d i)] with x hx h
    exact (Finset.sum_congr rfl fun i hi => by rw [h i hi]).le.trans hx
  exact ⟨summable_of_sum_le (fun _ => sq_nonneg _) hf,
    Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) hf⟩

variable [TopologicalSpace X] [CompactSpace X] [BorelSpace X] [CompleteSpace E]
  [IsProbabilityMeasure μ] [SecondCountableTopologyEither X E]

/-- Continuous dependence in operator norm on a kernel with the uniform norm. -/
def continuousOperatorKernelCLM : C(X × X, E →L[ℂ] E) →L[ℂ] Lp E 2 μ →L[ℂ] Lp E 2 μ := by
  let L : C(X × X, E →L[ℂ] E) →ₗ[ℂ] Lp E 2 μ →L[ℂ] Lp E 2 μ := {
    toFun := fun B => continuousOperatorKernel μ B
    map_add' := fun B D => by
      apply ContinuousLinearMap.ext
      intro v
      change ContinuousMap.toLp 2 μ ℂ (continuousOperatorKernelProfile μ (B + D) v) =
        ContinuousMap.toLp 2 μ ℂ (continuousOperatorKernelProfile μ B v) +
        ContinuousMap.toLp 2 μ ℂ (continuousOperatorKernelProfile μ D v)
      rw [← map_add]
      congr 1
      apply ContinuousMap.ext
      intro x
      simp only [continuousOperatorKernelProfile_apply, ContinuousMap.add_apply,
        add_apply]
      exact integral_add (integrable_continuousKernel_apply μ B v x)
        (integrable_continuousKernel_apply μ D v x)
    map_smul' := fun c B => by
      apply ContinuousLinearMap.ext
      intro v
      change ContinuousMap.toLp 2 μ ℂ (continuousOperatorKernelProfile μ (c • B) v) =
        c • ContinuousMap.toLp 2 μ ℂ (continuousOperatorKernelProfile μ B v)
      rw [← map_smul]
      congr 1
      apply ContinuousMap.ext
      intro x
      simp only [continuousOperatorKernelProfile_apply, ContinuousMap.smul_apply,
        smul_apply, integral_smul] }
  refine L.mkContinuous ‖(ContinuousMap.toLp 2 μ ℂ : C(X, E) →L[ℂ] Lp E 2 μ)‖ fun B => ?_
  have h : ‖continuousOperatorKernelProfile μ B‖ ≤ ‖B‖ := by
    unfold continuousOperatorKernelProfile
    exact LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _
  apply (ContinuousLinearMap.opNorm_comp_le _ (continuousOperatorKernelProfile μ B)).trans
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

@[simp] theorem continuousOperatorKernelCLM_apply (B : C(X × X, E →L[ℂ] E)) :
    continuousOperatorKernelCLM μ B = continuousOperatorKernel μ B := rfl

/-- A two-variable integrable estimate for the Hilbert–Schmidt norm. -/
theorem continuousOperatorKernel_basis_bound {ι κ : Type*}
    (b : HilbertBasis ι ℂ E) (d : HilbertBasis κ ℂ (Lp E 2 μ))
    (B : C(X × X, E →L[ℂ] E)) {g : X → X → ℝ} (hg : ∀ x, Integrable (g x) μ)
    (hi : Integrable (fun x => ∫ y, g x y ∂μ) μ)
    (hb : ∀ x, ∀ s : Finset ι, ∀ᵐ y ∂μ, ∑ i ∈ s, ‖(B (x,y)).adjoint (b i)‖ ^ 2 ≤ g x y) :
    IsHilbertSchmidt (continuousOperatorKernel μ B) ∧
      (∑' j, ‖continuousOperatorKernel μ B (d j)‖ ^ 2) ≤ ∫ x, ∫ y, g x y ∂μ ∂μ := by
  let R := continuousOperatorKernelRow μ B
  suffices hr : ∀ x, ∀ t : Finset κ, ∑ j ∈ t, ‖R x (d j)‖ ^ 2 ≤ ∫ y, g x y ∂μ by
    have h := l2_operator_basis_bound μ d (continuousOperatorKernel μ B) R hi
      (continuousOperatorKernel_ae_apply μ B) (fun t => Eventually.of_forall fun x => hr x t)
    obtain ⟨τ,e,_⟩ := exists_hilbertBasis ℂ (Lp E 2 μ)
    exact ⟨⟨τ,e,(hilbertSchmidtBasisIndependence _ _ _ _ _ d e).1.mp h.1⟩,h.2⟩
  intro x t
  have hrep (a : E) : ((R x).adjoint a : X → E) =ᵐ[μ] fun y => (B (x,y)).adjoint a := by
    rw [show R x = _ from rfl, continuousOperatorKernelRow_adjoint]
    exact ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℂ)
      (continuousOperatorKernelAdjointProfile B x a)
  have h := l2_operator_basis_bound μ b (R x).adjoint (fun y => (B (x,y)).adjoint)
    (hg x) hrep (hb x)
  obtain ⟨u,f,_⟩ := exists_hilbertBasis ℂ E
  have ha : IsHilbertSchmidt (R x).adjoint :=
    ⟨u,f,(hilbertSchmidtBasisIndependence _ _ _ _ _ b f).1.mp h.1⟩
  have hr := (isHilbertSchmidt_adjoint_iff (R x)).mpr ha
  have htr := hilbertSchmidtProductTrace _ _ _ _ (R x) (R x).adjoint d b hr ha
  obtain ⟨τ,e,he⟩ := hr
  have hd := (hilbertSchmidtBasisIndependence _ _ τ κ (R x) e d).1.mp he
  refine (hd.sum_le_tsum t (fun _ _ => sq_nonneg _)).trans (le_trans (le_of_eq ?_) h.2)
  rw [← traceIn_adjoint_comp_re (R x) d, htr.2.2, ← traceIn_adjoint_comp_re (R x).adjoint b,
    ContinuousLinearMap.adjoint_adjoint]

/-- Uniform estimate for the integral operator in any Hilbert basis. -/
theorem continuousOperatorKernel_hilbertSchmidt_le {ι κ : Type*}
    (b : HilbertBasis ι ℂ E) (d : HilbertBasis κ ℂ (Lp E 2 μ))
    (B : C(X × X, E →L[ℂ] E)) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ x y, ∀ s : Finset ι, ∑ i ∈ s, ‖(B (x,y)).adjoint (b i)‖ ^ 2 ≤ C ^ 2) :
    IsHilbertSchmidt (continuousOperatorKernel μ B) ∧
      hilbertSchmidtNormIn d (continuousOperatorKernel μ B) ≤ C := by
  have h := continuousOperatorKernel_basis_bound μ b d B (g := fun _ _ => C ^ 2)
    (fun _ => integrable_const _) (integrable_const _)
    (fun x s => Eventually.of_forall fun y => hb x y s)
  simp only [integral_const, probReal_univ, one_smul] at h
  exact ⟨h.1, (Real.sqrt_le_sqrt h.2).trans_eq (Real.sqrt_sq hc)⟩

end Langlands.Analysis.OperatorIdeals
