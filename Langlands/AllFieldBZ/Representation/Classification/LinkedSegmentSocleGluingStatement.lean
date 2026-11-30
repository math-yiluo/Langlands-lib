import Langlands.AllFieldBZ.Representation.Classification.SegmentProductPermutation
import Langlands.AllFieldBZ.Representation.Classification.SegmentReplacementRelations
import Langlands.Representation.Filtration.ObjectDefinitions

/-! The length-two filtration of the forward product of two linked segments. -/

namespace Langlands.AllFieldBZ.Classification

open CategoryTheory LocalFieldPackage.TopologicalData

universe uF uV

/-- One graded piece of the forward product of a preceding pair is the
union–intersection product. The other admits an embedding into the reverse
product. This is the two-factor filtration used in Zelevinsky's §6.7. -/
def LinkedSegmentSocleGluingStatement (F : LocalFieldPackage.{uF}) (T : F.TopologicalData) : Prop :=
  letI := T.topology
  ∀ (n : ℕ) (d : T.SegmentProductDatum.{uV,uF} n) (h₂ : d.length = 2),
    d.HasSegmentSocles →
    (d.segments ⟨0, by omega⟩).Precedes (d.segments ⟨1, by omega⟩) →
    let σ := d.shape.adjacentSwap 0 (by change 0 + 1 < d.length; omega)
    ∃ (U : T.Segment.{uV,uF}) (I : Option (T.Segment.{uV,uF}))
      (e : T.SegmentProductDatum.{uV,uF} n),
      (d.segments ⟨0, by omega⟩).IsUnionIntersectionReplacement
          (d.segments ⟨1, by omega⟩) U I ∧
        List.ofFn e.segments = U :: I.toList ∧
        e.HasSegmentSocles ∧
        ∃ (s : ObjectRepFiltration (Rep.of d.induced.representation) 2) (i j : Fin 2),
          i ≠ j ∧ Nonempty ((s.gradedRepresentation i).ρ.Equiv e.induced.representation) ∧
            ∃ f : (s.gradedRepresentation j).ρ.IntertwiningMap (d.permute σ).induced.representation,
              Function.Injective f

end Langlands.AllFieldBZ.Classification
