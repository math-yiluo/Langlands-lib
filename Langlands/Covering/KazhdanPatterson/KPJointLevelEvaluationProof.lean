import Langlands.Covering.KazhdanPatterson.KPJointLevelEvaluationStatement
import Langlands.Covering.KazhdanPatterson.KPPositiveOccurrenceTraceProof
import Langlands.Analysis.HilbertSchmidtEvaluationProof

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Archimedean
open Langlands.UnitaryOccurrence Langlands.HarmonicAnalysis Langlands.TraceFormula.IsotypicTrace
open scoped InnerProductSpace ContDiff Manifold

attribute [local irreducible] IsTraceClass leftModulus operatorTrace

/-- The positive test compressed to a subspace is trace class as soon as the
original test has dominated evaluations there. -/
theorem kpEvaluation_compression {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {X : Type} [MeasurableSpace X] (ν : Measure X)
    (j : E →L[ℂ] Lp ℂ 2 ν) (hj : j.adjoint ∘L j = 1) (A : E →L[ℂ] E)
    (W : Submodule ℂ E) [W.HasOrthogonalProjection]
    (k : X → E →L[ℂ] ℂ) (g : X → ℝ) (hg : Integrable g ν)
    (hk : ∀ z ∈ W, (j (A z) : X → ℂ) =ᵐ[ν] fun x => k x z)
    (hb : ∀ᵐ x ∂ν, ‖k x‖ ^ 2 ≤ g x) :
    IsTraceClass (W.starProjection ∘L ((A.adjoint ∘L A) ∘L W.starProjection)) := by
  let P := W.starProjection
  have h : IsHilbertSchmidt (j ∘L (A ∘L P)) := by
    refine (hilbertSchmidtDominatedEvaluation.{0,0,0} E X ν _ (fun x => k x ∘L P)
      (fun x => g x * ‖P‖ ^ 2) (hg.mul_const _) (fun z => hk _ (W.starProjection_apply_mem z)) ?_).1
    filter_upwards [hb] with x hx
    calc
      _ ≤ (‖k x‖ * ‖P‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ((k x).opNorm_comp_le P) _
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  have hs : IsHilbertSchmidt (A ∘L P) := by
    have hi := isHilbertSchmidt_postcomp _ j.adjoint h
    rw [← ContinuousLinearMap.comp_assoc, hj] at hi
    exact hi
  have ht := hilbertSchmidtProductTraceClass E E _ _ hs (isHilbertSchmidt_adjoint _ hs)
  have hp : P.adjoint = P := isSelfAdjoint_starProjection W
  rw [ContinuousLinearMap.adjoint_comp, hp, ContinuousLinearMap.comp_assoc] at ht
  rw [ContinuousLinearMap.comp_assoc]
  exact ht

set_option maxHeartbeats 900000 in
/-- Derive trace class of a finite product with a positive manifold test
from dominated evaluation at joint levels. -/
theorem kpJointLevelEvaluation : KPJointLevelEvaluationStatement := by
  intro G _ S D _ _ _ _ _ _ _ _ _ E _ _ _ π ι U μ _ hn hc hU hd F _ _ M _ J H _ _ _ _ _ m _
    σ hσ hu hcomm t X _ ν j hj A hev f l hl
  choose V _ hV hf using fun v =>
    Hecke.TestFunction.commonCompactOpenBiInvariance (D v) {f v} ⊤
  let W := fixedSpace π (kpJointLevel ι U (fun v => (V v).toSubgroup))
  let B := kpFiniteTests π ι μ hn hc f l
  let N := A.adjoint ∘L A
  let P := (fixedSpace π U).starProjection
  have hW (x : E) : B (P x) ∈ W := by
    refine mem_kpJointLevel_fixedSpace π ι U _ (kpFiniteTests_fixed π ι U μ hn hc f hU l
      ((fixedSpace π U).starProjection_apply_mem x)) ?_
    intro v b hb
    exact kpFiniteTests_leftFixed π ι μ hn hc f hd v b
      ((hf v (f v) (Finset.mem_singleton_self _)).1 ⟨b, hb⟩) (hl v) _
  have hN (b : G) : Commute N (π b) :=
    PositiveOccurrence.positive m hσ hσ hu hu (π b)
      (fun a z => DFunLike.congr_fun (hcomm a b).symm.eq z) t
  have hB : Commute N B := kpFiniteTests_commute π ι μ hn hc f N (fun v b => hN (ι v b)) l
  obtain ⟨k, g, hg, hk, hb⟩ := hev V hV
  have ht := kpEvaluation_compression ν j hj A W k g hg hk hb
  have he : B ∘L (N ∘L P) = (W.starProjection ∘L (N ∘L W.starProjection)) ∘L (B ∘L P) := by
    ext1 x
    simp only [ContinuousLinearMap.comp_apply, Submodule.starProjection_eq_self_iff.mpr (hW x)]
    have hw : N (B (P x)) ∈ W := mem_fixedSpace_of_commute (fun b => (hN b).eq) (hW x)
    rw [Submodule.starProjection_eq_self_iff.mpr hw]
    exact DFunLike.congr_fun hB.symm.eq (P x)
  change IsTraceClass (B ∘L (N ∘L P))
  rw [he]
  exact isTraceClass_precomp _ _ ht

end Langlands.KazhdanPatterson
