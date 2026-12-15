import Langlands.Analysis.HilbertSchmidtIntegralKernel
import Langlands.Analysis.HilbertSchmidtEvaluationProof
import Langlands.Analysis.HilbertSchmidtProductTraceProof
import Langlands.Analysis.TraceClassKernelDiagonalCore
import Langlands.Analysis.OperatorTraceProof
import Langlands.Automorphic.GroupSchemeQuotientL2CompactPart

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open MeasureTheory Filter Set
open scoped ComplexConjugate

namespace Langlands.KazhdanPatterson.RankTwoMoments

open Langlands.Analysis.OperatorIdeals Langlands.Automorphic.GroupSchemeFunctions

universe v
variable {X : Type*} {E : Type v} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {A C : E →L[ℂ] Lp ℂ 2 μ} {k m : X → E}

/-- Row vectors representing the evaluations of an operator into scalar L²,
with integrable squared norms. -/
def HasL2Rows (A : E →L[ℂ] Lp ℂ 2 μ) (k : X → E) : Prop :=
  Integrable (fun x => ‖k x‖ ^ 2) μ ∧ ∀ z : E, (A z : X → ℂ) =ᵐ[μ] fun x => inner ℂ (k x) z

theorem HasL2Rows.hs (ha : HasL2Rows A k) : IsHilbertSchmidt A ∧
    ∀ (ι : Type v) (b : HilbertBasis ι ℂ E), Summable fun i => ‖A (b i)‖ ^ 2 := by
  have h := hilbertSchmidtDominatedEvaluation E X μ A (fun x => InnerProductSpace.toDual ℂ E (k x))
    _ ha.1 ha.2 (ae_of_all _ fun x => by simp)
  exact ⟨h.1, fun ι b => (h.2 ι b).1⟩

private lemma integral_sq_norm (f : Lp ℂ 2 μ) : (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner f f)]
  simp only [← norm_sq_eq_re_inner (𝕜 := ℂ)]

/-- Integrating the row pairing computes the trace of the product. -/
theorem HasL2Rows.trace [TopologicalSpace.SeparableSpace E] (ha : HasL2Rows A k)
    (hc : HasL2Rows C m) :
    IsTraceClass (A ∘L C.adjoint) ∧ Integrable (fun x => inner ℂ (k x) (m x)) μ ∧
      operatorTrace (A ∘L C.adjoint) = ∫ x, inner ℂ (k x) (m x) ∂μ := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ E
  obtain ⟨κ, u, _⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 μ)
  have : Countable ι := countable_of_hilbertBasis b
  have hA := ha.hs.1
  have hC := isHilbertSchmidt_adjoint _ hc.hs.1
  have ht := hilbertSchmidtProductTraceClass _ _ _ _ hC hA
  let q (i : ι) (x : X) := inner ℂ (C (b i) x) (A (b i) x)
  have hq (i : ι) : Integrable (q i) μ := L2.integrable_inner _ _
  have hs : Summable (fun i => ∫ x, ‖q i x‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
      (((ha.hs.2 ι b).add (hc.hs.2 ι b)).div_const 2)
    intro i
    have h2 (f : Lp ℂ 2 μ) : Integrable (fun x => ‖f x‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
    rw [← integral_sq_norm, ← integral_sq_norm, ← integral_add (h2 _) (h2 _), ← integral_div]
    refine integral_mono (hq i).norm (((h2 _).add (h2 _)).div_const 2) fun x => ?_
    exact (norm_inner_le_norm _ _).trans (by nlinarith [sq_nonneg (‖A (b i) x‖ - ‖C (b i) x‖)])
  have hd : (fun x => ∑' i, q i x) =ᵐ[μ] fun x => inner ℂ (k x) (m x) := by
    filter_upwards [ae_all_iff.mpr fun i => ha.2 (b i), ae_all_iff.mpr fun i => hc.2 (b i)]
      with x hx hy
    rw [← b.tsum_inner_mul_inner]
    refine tsum_congr fun i => ?_
    unfold q
    rw [RCLike.inner_apply, hx i, hy i, inner_conj_symm]
  refine ⟨ht, (KernelDiagonal.integrable_tsum_of_summable_integral_norm hq hs).congr hd, ?_⟩
  rw [(operatorTraceBasis _ _ _ u ht).2,
    ← (hilbertSchmidtProductTrace _ _ _ _ _ _ b u hA hC).2.2, ← integral_congr_ae hd,
    ← integral_tsum_of_summable_integral_norm hq hs, traceIn]
  exact tsum_congr fun i => by rw [ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, L2.inner_def]

variable {D : Set X}

/-- On a cutoff set the rows are required to be square integrable only
with respect to the restricted measure. -/
def HasCutoffRows (A : E →L[ℂ] Lp ℂ 2 μ) (k : X → E) (D : Set X) : Prop :=
  MemLp k 2 (μ.restrict D) ∧
    ∀ z : E, (A z : X → ℂ) =ᵐ[μ.restrict D] fun x => inner ℂ (k x) z

omit [CompleteSpace E] in
theorem HasCutoffRows.submodule (ha : HasCutoffRows A k D) (P : Submodule ℂ E)
    [CompleteSpace P] : HasCutoffRows (A ∘L P.subtypeL) (P.orthogonalProjectionOnto ∘ k) D := by
  refine ⟨P.orthogonalProjectionOnto.comp_memLp' ha.1, fun z => ?_⟩
  simpa only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, Function.comp_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
    using ha.2 z

omit [CompleteSpace E] in
theorem HasCutoffRows.cut (ha : HasCutoffRows A k D) (hD : MeasurableSet D) :
    HasL2Rows (quotientL2Indicator hD ∘L A) (D.indicator k) := by
  have hk := (memLp_indicator_iff_restrict hD.nullMeasurableSet).mpr ha.1
  refine ⟨(memLp_two_iff_integrable_sq_norm hk.aestronglyMeasurable).mp hk, fun z => ?_⟩
  filter_upwards [quotientL2Indicator_ae hD (A z), (ae_restrict_iff' hD).mp (ha.2 z)] with x hx hx'
  rw [ContinuousLinearMap.comp_apply, hx]
  by_cases h : x ∈ D <;> simp [h, hx']

theorem cutoff_adjoint (hD : MeasurableSet D) :
    (quotientL2Indicator (ν := μ) hD).adjoint = quotientL2Indicator hD := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [quotientL2Indicator_ae hD x, quotientL2Indicator_ae hD y] with t hx hy
  rw [hx, hy]
  by_cases h : t ∈ D <;> simp [h]

theorem cutoff_idempotent (hD : MeasurableSet D) :
    quotientL2Indicator (ν := μ) hD ∘L quotientL2Indicator hD = quotientL2Indicator hD := by
  apply ContinuousLinearMap.ext
  intro z
  apply Lp.ext
  filter_upwards [quotientL2Indicator_ae hD (quotientL2Indicator hD z),
    quotientL2Indicator_ae hD z] with x hx hy
  rw [ContinuousLinearMap.comp_apply, hx]
  by_cases h : x ∈ D <;> simp [h, hy]

theorem HasCutoffRows.trace [TopologicalSpace.SeparableSpace E] (ha : HasCutoffRows A k D)
    (hc : HasCutoffRows C m D) (hD : MeasurableSet D) :
    let χ := quotientL2Indicator (ν := μ) hD
    IsTraceClass (χ ∘L A ∘L C.adjoint ∘L χ) ∧ IntegrableOn (fun x => inner ℂ (k x) (m x)) D μ ∧
      operatorTrace (χ ∘L A ∘L C.adjoint ∘L χ) = ∫ x in D, inner ℂ (k x) (m x) ∂μ := by
  have h := (ha.cut hD).trace (hc.cut hD)
  have he : (fun x => inner ℂ (D.indicator k x) (D.indicator m x)) =
      D.indicator fun x => inner ℂ (k x) (m x) := by
    funext x
    by_cases hx : x ∈ D <;> simp [hx]
  rw [he, integral_indicator hD, integrable_indicator_iff hD, ContinuousLinearMap.adjoint_comp,
    cutoff_adjoint, ContinuousLinearMap.comp_assoc] at h
  exact h

end Langlands.KazhdanPatterson.RankTwoMoments
