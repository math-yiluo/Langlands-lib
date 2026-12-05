import Langlands.AllFieldBZ.Representation.Classification.SegmentSocleProductEmbeddingProof
import Langlands.AllFieldBZ.Representation.Classification.OrderedSegmentProductSocleProof
import Langlands.AllFieldBZ.Representation.Classification.UnlinkedSegmentSocleProductIrreducibleProof
import Langlands.AllFieldBZ.Representation.Classification.LinkedSegmentSocleEmbeddingReductionProof
import Langlands.AllFieldBZ.Representation.Classification.MultisegmentSocleExhaustionStatement
import Langlands.AllFieldBZ.Representation.Classification.SegmentSocleProductEmbeddingStatement
import Langlands.AllFieldBZ.Representation.Classification.OrderedSegmentProductSocleStatement
import Langlands.AllFieldBZ.Representation.Classification.LinkedSegmentSocleEmbeddingReductionStatement
import Langlands.AllFieldBZ.Representation.Classification.AdjacentUnlinkedSegmentSocleSwap
import Langlands.AllFieldBZ.Representation.Classification.SegmentSocleInversionReduction
import Langlands.AllFieldBZ.Representation.Classification.CuspidalIntegralTwistFreenessProof

/-! The ordered-socle exhaustion from the local reductions. -/

namespace Langlands.AllFieldBZ.Classification

open LocalFieldPackage.TopologicalData

universe uF uV

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)

/-- Apply inversion minimization to the actual embedding data. The strong
socle theorem for the ordered product identifies the given representation. -/
theorem multisegmentSocleExhaustion_of
    (hEmb : SegmentSocleProductEmbeddingStatement.{uF,uV})
    (hOrd : OrderedSegmentProductSocleStatement.{uF,max uF uV} F T)
    (hUnlinked : UnlinkedSegmentSocleProductIrreducibleStatement.{uF,max uF uV} F T)
    (hLinked : LinkedSegmentSocleEmbeddingReductionStatement.{uF,max uF uV} F T) :
    MultisegmentSocleExhaustionStatement.{uF,uV} F T := by
  let _ := T.topology
  intro n π hπ
  have hSwap : HasUnlinkedSocleEmbeddingSwaps.{uF,max uF uV} π := by
    intro d j h hu hd
    obtain ⟨e⟩ := adjacentUnlinkedSegmentSocleSwap T hUnlinked d hd.1 j h hu
    exact ⟨hd.1.permute _, hd.2.of_equiv (SmoothRep.equivOfIso e)⟩
  obtain ⟨d, ho, hd⟩ :=
    hSwap.exists_ordered (cuspidalIntegralTwistFreeness T) hLinked (hEmb F T n π hπ)
  exact ⟨d.multisegment, d.multisegment_degree, d, rfl,
    hd.isZelevinskySocle_of_exists (hOrd n d ho hd.1)⟩


/-- Every irreducible smooth representation is an ordered multisegment socle. -/
theorem multisegmentSocleExhaustion (F : LocalFieldPackage.{uF}) (T : F.TopologicalData) :
    MultisegmentSocleExhaustionStatement.{uF,uV} F T :=
  multisegmentSocleExhaustion_of T segmentSocleProductEmbedding (orderedSegmentProductSocle F T)
    (unlinkedSegmentSocleProductIrreducible F T) (linkedSegmentSocleEmbeddingReduction F T)

end Langlands.AllFieldBZ.Classification
