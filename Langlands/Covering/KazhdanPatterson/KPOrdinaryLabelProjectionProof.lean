import Langlands.Covering.KazhdanPatterson.KPOrdinaryLabelProjectionStatement
import Langlands.Analysis.TraceClassIdealProof
import Langlands.TraceFormula.IsotypicHeckeFactorization

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

namespace Langlands.KazhdanPatterson

open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.TraceFormula
open scoped Classical

/-- On the full discrete sum, the modified compression is a product of
bounded operators with a trace class left factor. -/
private theorem label_compression {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (D F : Submodule ℂ E) [CompleteSpace D] [CompleteSpace F] (h : F ≤ D)
    (T : E →L[ℂ] E) (ht : IsTraceClass (D.orthogonalProjectionOnto ∘L T ∘L D.subtypeL)) :
    IsTraceClass (D.orthogonalProjectionOnto ∘L (T ∘L F.starProjection) ∘L D.subtypeL) := by
  let U := D.orthogonalProjectionOnto ∘L F.starProjection ∘L D.subtypeL
  have he : D.orthogonalProjectionOnto ∘L (T ∘L F.starProjection) ∘L D.subtypeL =
      (D.orthogonalProjectionOnto ∘L T ∘L D.subtypeL).comp U := by
    ext1 x
    change D.orthogonalProjectionOnto (T (F.starProjection x.val)) =
      D.orthogonalProjectionOnto (T (D.starProjection (F.starProjection x.val)))
    rw [Submodule.starProjection_eq_self_iff.mpr (h (F.starProjection_apply_mem _))]
  rw [he]
  exact isTraceClass_precomp _ U ht

private theorem label_weight {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A : Set (Submodule ℂ E)) (d : Submodule ℂ E → ℝ) (a : ℝ)
    (ho : A.Pairwise (fun P Q => P ⟂ Q)) (P : Submodule ℂ E) (hp : P ∈ A)
    (hc : IsClosed (P : Set E)) (r : ℂ) (X B : E →L[ℂ] E) :
    kpDiscreteTraceWeight A ((r • X) ∘L (B ∘L (kpOrdinaryLabelSpace A d a).starProjection)) P =
      if d P = a then r * kpDiscreteTraceWeight A (X ∘L B) P else 0 := by
  let : CompleteSpace P := hc.completeSpace_coe
  let F := kpOrdinaryLabelSpace A d a
  unfold kpDiscreteTraceWeight
  rw [dite_eq_left ⟨hp, hc⟩, dite_eq_left ⟨hp, hc⟩]
  split_ifs with ha
  · have hle : P ≤ F := (le_sSup (s := {Q ∈ A | d Q = a}) ⟨hp, ha⟩).trans
      (Submodule.le_topologicalClosure _)
    have he : P.orthogonalProjectionOnto ∘L ((r • X) ∘L (B ∘L F.starProjection)) ∘L P.subtypeL =
        r • (P.orthogonalProjectionOnto ∘L (X ∘L B) ∘L P.subtypeL) := by
      ext1 x
      have hs : F.starProjection x.val = x.val :=
        Submodule.starProjection_eq_self_iff.mpr (hle x.property)
      simp only [ContinuousLinearMap.comp_apply, smul_apply,
        Submodule.subtypeL_apply, hs, map_smul]
    exact (congrArg operatorTrace he).trans (operatorTrace_smul_any r _)
  · have hle : F ≤ Pᗮ := by
      refine Submodule.topologicalClosure_minimal _ (sSup_le fun Q hq => ?_) P.isClosed_orthogonal
      exact (ho hq.1 hp (fun he => ha (he ▸ hq.2))).le
    have hz : P.orthogonalProjectionOnto ∘L ((r • X) ∘L (B ∘L F.starProjection)) ∘L P.subtypeL = 0 := by
      ext1 x
      have h0 : F.orthogonalProjectionOnto x.val = 0 :=
        Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
          (Submodule.orthogonal_le hle (P.le_orthogonal_orthogonal x.property))
      have h0' : F.starProjection x.val = 0 := congrArg F.subtype h0
      simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, h0', map_zero,
        zero_apply]
    exact (congrArg operatorTrace hz).trans operatorTrace_zero

theorem kpOrdinaryLabelProjection : KPOrdinaryLabelProjectionStatement := by
  intro E G _ _ _ _ π hπ A hi ho D _ hd d a
  have hle : kpOrdinaryLabelSpace A d a ≤ D := by
    rw [← hd]
    exact Submodule.topologicalClosure_mono (sSup_le fun P h => le_sSup h.1)
  refine ⟨starProjection_map_comm π hπ ?_, label_compression D _ hle,
    fun P hp => label_weight A d a ho P hp (hi P hp).1⟩
  exact topologicalClosure_sSup_invariant π hπ {P ∈ A | d P = a} fun P h => (hi P h.1).2.2.1

end Langlands.KazhdanPatterson
