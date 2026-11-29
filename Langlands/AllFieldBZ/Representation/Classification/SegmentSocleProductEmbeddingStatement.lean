import Langlands.AllFieldBZ.Representation.Classification.SegmentProductDatum

/-! Embedding irreducible representations in products of single-segment socles. -/

namespace Langlands.AllFieldBZ.Classification

open LocalFieldPackage.TopologicalData

universe uF uV

/-- Every irreducible representation embeds in an actual product of segment
socles. The empty product is allowed in rank zero. -/
def SegmentSocleProductEmbeddingStatement : Prop :=
  ∀ (F : LocalFieldPackage.{uF}) (T : F.TopologicalData),
    letI := T.topology
    ∀ (n : ℕ) (π : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear n F.Carrier)),
      π.IsIrreducible → ∃ d : SegmentProductDatum.{max uF uV,uF} T n, d.HasSocleEmbedding π

end Langlands.AllFieldBZ.Classification
