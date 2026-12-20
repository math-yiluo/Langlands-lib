import Langlands.Analysis.SchwartzModelKernel
import Langlands.Covering.KazhdanPatterson.KPTraceField

/-! # Trace summability for products of compact model operators -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open MeasureTheory Filter
open scoped InnerProductSpace ContDiff

namespace Langlands.KazhdanPatterson
open Langlands.Analysis.OperatorIdeals

section Space

variable (E F : Type*) [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Norm-continuous operator families with rapid decay in the trace pairing.
The submodule structure permits finite linear combinations of convolution products. -/
def kpRapidTrace : Submodule ℂ (E → F →L[ℂ] F) where
  carrier := {S | Continuous S ∧ ∀ q : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
    HasTracePairingBound (S x) (C * (1 + ‖x‖) ^ (-(q : ℝ)))}
  zero_mem' := by
    refine ⟨continuous_const, fun q => ⟨0,le_rfl,fun x => ⟨isTraceClass_zero,by simp,?_⟩⟩⟩
    intro A
    simp [operatorTrace_zero]
  add_mem' := by
    rintro S T ⟨hs,hs'⟩ ⟨ht,ht'⟩
    refine ⟨hs.add ht, fun q => ?_⟩
    obtain ⟨c,hc,hsq⟩ := hs' q
    obtain ⟨d,hd,htq⟩ := ht' q
    refine ⟨c+d, by positivity,fun x => ⟨isTraceClass_add _ _ (hsq x).1 (htq x).1, by positivity,?_⟩⟩
    intro A
    rw [Pi.add_apply, ContinuousLinearMap.comp_add, operatorTrace_add _ _
      (isTraceClass_postcomp _ _ (hsq x).1) (isTraceClass_postcomp _ _ (htq x).1),
      add_mul, mul_add]
    exact (norm_add_le _ _).trans (add_le_add ((hsq x).2.2 A) ((htq x).2.2 A))
  smul_mem' := by
    rintro z S ⟨hs,hs'⟩
    refine ⟨hs.const_smul z,fun q => ?_⟩
    obtain ⟨c,hc,hsq⟩ := hs' q
    refine ⟨‖z‖*c, by positivity,fun x => ⟨isTraceClass_smul z _ (hsq x).1,by positivity,?_⟩⟩
    intro A
    rw [Pi.smul_apply,ContinuousLinearMap.comp_smul,operatorTrace_smul _ _
      (isTraceClass_postcomp _ _ (hsq x).1),norm_mul]
    exact (mul_le_mul_of_nonneg_left ((hsq x).2.2 A) (norm_nonneg _)).trans_eq (by ring)

end Space

section Model

variable {V X H E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set V} [CompactSpace K]
  [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [SecondCountableTopologyEither X H] [NormedAddCommGroup E]

/-- The two kernels can be different. The first supplies all the power decay
while only the uniform bound on the second is needed. -/
theorem kpRapidTrace_of_model (ν : Measure X) [IsProbabilityMeasure ν]
    (ρ : C(K,ℂ) →L[ℂ] H →L[ℂ] H)
    (hρ : ∀ f : V → ℂ, ∀ hf : ContDiff ℝ ∞ f, (∀ x, x ∉ K → f x = 0) →
      IsHilbertSchmidt (ρ ⟨fun x => f x, hf.continuous.comp continuous_subtype_val⟩))
    (P Q : SchwartzModelKernel X E K) :
    (fun x => P.operator ρ ν x ∘L (Q.operator ρ ν x).adjoint) ∈ kpRapidTrace E (Lp H 2 ν) := by
  refine ⟨(P.operator ρ ν).continuous.clm_comp
    (ContinuousLinearMap.adjoint.continuous.comp (Q.operator ρ ν).continuous),fun q => ?_⟩
  obtain ⟨ι,d,_⟩ := exists_hilbertBasis ℂ (Lp H 2 ν)
  obtain ⟨c,hc,hp⟩ := P.rapid ρ ν hρ d q
  obtain ⟨e,he,hq⟩ := Q.rapid ρ ν hρ d 0
  simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one] at hq
  refine ⟨c*e,by positivity, fun x => ?_⟩
  have h := HasTracePairingBound.of_hilbertSchmidt d _ _ (hp x).1 (hq x).1
  refine ⟨h.1,by positivity,fun A => (h.2.2 A).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [mul_right_comm c]
  exact mul_le_mul (hp x).2 (hq x).2 (Real.sqrt_nonneg _) (by positivity)

end Model

namespace KPTraceSummable

variable {J E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (μ : Measure E) (W : J → Submodule ℂ F) [∀ i, CompleteSpace (W i)]
  [∀ i, TopologicalSpace.SeparableSpace (W i)] (ho : Pairwise fun i j => W i ⟂ W j)
  {S : E → F →L[ℂ] F} (hS : S ∈ kpRapidTrace E F) (B : ∀ i, E → W i →L[ℂ] W i)
  (hm : ∀ i y z, AEStronglyMeasurable (fun x => ⟪y,B i x z⟫_ℂ) μ)

include ho hS hm in
/-- An integrable bound after one inverse power weight suffices. -/
theorem of_rapid [SecondCountableTopology E] (b : E → ℝ) (hb : ∀ᵐ x ∂μ, 0 ≤ b x)
    (hB : ∀ i, ∀ᵐ x ∂μ, ‖B i x‖ ≤ b x) (q : ℕ)
    (hi : Integrable (fun x => b x * (1 + ‖x‖) ^ (-(q : ℝ))) μ) :
    KPTraceSummable (J := J) (E := fun _ => E) (H := fun i => W i) (fun _ => μ)
      (fun i x => B i x ∘L orthogonalCompression (W i) (S x)) := by
  obtain ⟨C,_,hC⟩ := hS.2 q
  let A : KPTraceField (H := F) μ := {
    S := S
    c := fun x => C * (1 + ‖x‖) ^ (-(q : ℝ))
    measurable := fun z => (hS.1.clm_apply (continuous_const (y := z))).aestronglyMeasurable
    bound := Eventually.of_forall hC }
  exact A.traceSummable W ho B b hb hB hm (hi.const_mul C)
    (Eventually.of_forall fun x => le_of_eq (mul_left_comm _ _ _))

include ho hS hm in
/-- In particular uniform polynomial growth of the multipliers suffices for
absolute convergence over the orthogonal spectrum and a Euclidean parameter. -/
theorem of_rapid_polynomial [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
    (b p : ℝ) (hb : 0 ≤ b) (hB : ∀ i, ∀ᵐ x ∂μ, ‖B i x‖ ≤ b * (1 + ‖x‖) ^ p) :
    KPTraceSummable (J := J) (E := fun _ => E) (H := fun i => W i) (fun _ => μ)
      (fun i x => B i x ∘L orthogonalCompression (W i) (S x)) := by
  obtain ⟨q,hq⟩ := exists_nat_gt ((Module.finrank ℝ E : ℝ) + p)
  refine of_rapid μ W ho hS B hm _ (Eventually.of_forall fun x => by positivity) hB q ?_
  have h : (Module.finrank ℝ E : ℝ) < q - p := lt_sub_iff_add_lt.mpr hq
  refine ((integrable_one_add_norm (μ := μ) h).const_mul b).congr (Eventually.of_forall fun x => ?_)
  simp only [mul_assoc, ← Real.rpow_add (by positivity : 0 < 1 + ‖x‖)]
  ring_nf

end KPTraceSummable
end Langlands.KazhdanPatterson
