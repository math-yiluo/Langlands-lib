import Langlands.AllFieldBZ.Representation.Classification.SegmentReplacementRelations
import Langlands.Representation.Filtration.ObjectDefinitions

/-! The two-factor structure for a linked pair in precedence order. -/

namespace Langlands.AllFieldBZ.Classification

open CategoryTheory LocalFieldPackage.TopologicalData

universe uF uV

variable (F : LocalFieldPackage.{uF}) (T : F.TopologicalData)

/-- Ze80 Proposition 4.6: if `Δ' = d.segments 1` precedes `Δ = d.segments 0`,
then `⟨Δ⟩ × ⟨Δ'⟩` has a unique irreducible subrepresentation `ω₀`, the
quotient by `ω₀` is isomorphic to the irreducible product
`ω = ⟨Δ ∪ Δ'⟩ × ⟨Δ ∩ Δ'⟩` (the intersection omitted when empty), and
`ω₀` is not isomorphic to `ω`. -/
def LinkedSegmentSocleReverseProductStructure : Prop :=
  letI := T.topology
  ∀ (n : ℕ) (d : T.SegmentProductDatum.{uV, uF} n) (h₂ : d.length = 2),
    d.HasSegmentSocles →
    (d.segments ⟨1, by omega⟩).Precedes (d.segments ⟨0, by omega⟩) →
    ∃ (U : T.Segment.{uV, uF}) (I : Option (T.Segment.{uV, uF}))
      (e : T.SegmentProductDatum.{uV, uF} n),
      (d.segments ⟨0, by omega⟩).IsUnionIntersectionReplacement
          (d.segments ⟨1, by omega⟩) U I ∧
        List.ofFn e.segments = U :: I.toList ∧
        e.HasSegmentSocles ∧
        Representation.IsIrreducible e.induced.representation ∧
        ∃ s : ObjectRepFiltration (Rep.of d.induced.representation) 2,
          s.HasSimpleFactors ∧
            Nonempty ((s.gradedRepresentation 1).ρ.Equiv e.induced.representation) ∧
            ¬ Nonempty ((s.gradedRepresentation 0).ρ.Equiv e.induced.representation) ∧
            ∀ K : Subrepresentation d.induced.representation,
              Representation.IsIrreducible K.toRepresentation →
                K = s.subrepresentation 1

/-- Ze80 Proposition 4.6, step (1): the full conclusion of
`LinkedSegmentSocleReverseProductStructure` for a socle datum `⟨Δ⟩ × ⟨Δ'⟩`
whose second segment `Δ'` precedes and is juxtaposed with the first `Δ`. -/
def JuxtaposedSegmentSocleReverseProductStructure : Prop :=
  letI := T.topology
  ∀ (n : ℕ) (d : T.SegmentProductDatum.{uV, uF} n) (h₂ : d.length = 2),
    d.HasSegmentSocles →
    (d.segments ⟨1, by omega⟩).Precedes (d.segments ⟨0, by omega⟩) →
    (d.segments ⟨1, by omega⟩).IsJuxtaposed (d.segments ⟨0, by omega⟩) →
    ∃ (U : T.Segment.{uV, uF}) (I : Option (T.Segment.{uV, uF}))
      (e : T.SegmentProductDatum.{uV, uF} n),
      (d.segments ⟨0, by omega⟩).IsUnionIntersectionReplacement
          (d.segments ⟨1, by omega⟩) U I ∧
        List.ofFn e.segments = U :: I.toList ∧
        e.HasSegmentSocles ∧
        Representation.IsIrreducible e.induced.representation ∧
        ∃ s : ObjectRepFiltration (Rep.of d.induced.representation) 2,
          s.HasSimpleFactors ∧
            Nonempty ((s.gradedRepresentation 1).ρ.Equiv e.induced.representation) ∧
            ¬ Nonempty ((s.gradedRepresentation 0).ρ.Equiv e.induced.representation) ∧
            ∀ K : Subrepresentation d.induced.representation,
              Representation.IsIrreducible K.toRepresentation →
                K = s.subrepresentation 1

/-- Ze80 Proposition 4.6, step (2): if `Δ'` precedes `Δ`, then
`Hom(⟨Δ⟩ × ⟨Δ'⟩, ω) ≠ 0` for every socle datum `e` of the union followed by
the optional intersection, where `ω = e.induced`. -/
def LinkedSegmentSocleReverseProductQuotientHom : Prop :=
  letI := T.topology
  ∀ (n : ℕ) (d : T.SegmentProductDatum.{uV, uF} n) (h₂ : d.length = 2),
    d.HasSegmentSocles →
    (d.segments ⟨1, by omega⟩).Precedes (d.segments ⟨0, by omega⟩) →
    ∀ (U : T.Segment.{uV, uF}) (I : Option (T.Segment.{uV, uF}))
      (e : T.SegmentProductDatum.{uV, uF} n),
      (d.segments ⟨0, by omega⟩).IsUnionIntersectionReplacement
          (d.segments ⟨1, by omega⟩) U I →
        List.ofFn e.segments = U :: I.toList →
        e.HasSegmentSocles →
        ∃ f : d.induced.representation.IntertwiningMap e.induced.representation, f ≠ 0

end Langlands.AllFieldBZ.Classification
