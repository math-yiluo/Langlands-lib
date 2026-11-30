import Langlands.AllFieldBZ.Representation.Classification.SegmentProductPermutation
import Langlands.AllFieldBZ.Representation.Classification.SegmentReplacementRelations

/-! The local reduction for an irreducible subrepresentation of a segment product. -/

namespace Langlands.AllFieldBZ.Classification

open LocalFieldPackage.TopologicalData

universe uF uV

/-- Zelevinsky's §6.7 local step for a preceding pair of adjacent factors.
The original irreducible representation embeds after the swap or after
replacement by the union and any nonempty intersection. -/
def LinkedSegmentSocleEmbeddingReductionStatement
    (F : LocalFieldPackage.{uF}) (T : F.TopologicalData) : Prop :=
  letI := T.topology
  ∀ (n : ℕ) (d : SegmentProductDatum.{uV,uF} T n)
    (π : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear n F.Carrier))
    (j : ℕ) (h : j + 1 < d.length),
    (d.segments ⟨j, by omega⟩).Precedes (d.segments ⟨j + 1, h⟩) →
    d.HasSocleEmbedding π →
    (d.permute (d.shape.adjacentSwap j h)).HasSocleEmbedding π ∨
      ∃ (U : Segment.{uV,uF} T) (I : Option (Segment.{uV,uF} T))
        (e : SegmentProductDatum.{uV,uF} T n),
        (d.segments ⟨j, by omega⟩).IsUnionIntersectionReplacement
          (d.segments ⟨j + 1, h⟩) U I ∧
        List.ofFn e.segments =
          (List.ofFn d.segments).take j ++ [U] ++ I.toList ++
            (List.ofFn d.segments).drop (j + 2) ∧
        e.HasSocleEmbedding π

end Langlands.AllFieldBZ.Classification
