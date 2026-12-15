import Langlands.Covering.KazhdanPatterson.KPDiscreteWordComparisonStatement
import Langlands.Covering.KazhdanPatterson.KPOrdinaryFibreProof
import Langlands.Covering.KazhdanPatterson.KPSignedPacketMomentProof
import Langlands.Covering.KazhdanPatterson.KPDiscreteManifoldMomentReductionProof

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Archimedean
open Langlands.Global Langlands.Automorphic Langlands.Unramified RankTwoMoments
open scoped _root_.InnerProductSpace ContDiff Manifold Classical

set_option maxHeartbeats 1200000 in
/-- Filter both expansions at the outside system, then separate the positive traces. -/
theorem kpDiscreteWordComparison : KPDiscreteWordComparisonStatement := by
  intro K _ _ _ V W w₀ I O A F z x y hy hx s L i p q E _ _ _ M _ J G _ _ _ _ _ _ _ _ μ _
    P Q hP hQ d e u hu h
  obtain ⟨hL, _, _, hgroup⟩ := kpOrdinaryFibre K V O x y hy hx
  refine ⟨hL, ?_⟩
  let R : A ⊕ L → ManifoldTestFunction J G → ℂ := Sum.elim P Q
  have hR : ∀ k, KPManifoldTraceFactor J μ (R k) := by
    rintro (a | l)
    · exact hP a
    · exact hQ l
  unfold KPManifoldTraceFactor at hR
  choose H add ip complete σ hc hiso hirr ht using hR
  refine kpDiscreteManifoldMomentReduction W A L F _ E M J G μ H σ hc hiso hirr
    (fun k t => (ht k t).1) (Sum.elim d e) u hu ?_
  intro r f t
  obtain ⟨a, b, T, U, ha, hb, hline, hi, hp, hq⟩ := h r f t
  obtain ⟨hc', hj⟩ := hgroup b U hb
  refine kpSignedPacketMoment W I _ A L w₀ y hy z _ a _ T U ha hc' hline i Sum.inl hi hj _ ?_ ?_
  · intro j
    simp only [Sum.elim_inl, one_mul, hp, ← (ht (.inl j) t).2, R]
  · intro l
    simp only [Sum.elim_inr, neg_mul, ← (ht (.inr l) t).2, R]
    change _ = -(∑' j : s, b j.val)
    rw [hq l]
    split <;> simp

end Langlands.KazhdanPatterson
