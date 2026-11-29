import Langlands.AllFieldBZ.Representation.Classification.SegmentProductDatum

/-! Support relations for the replacement of a linked pair. -/

namespace Langlands.AllFieldBZ.LocalFieldPackage.TopologicalData.Segment

universe uF uV

variable {F : LocalFieldPackage.{uF}} {T : F.TopologicalData}

/-- Linked segments with disjoint supports. -/
def IsJuxtaposed (Δ₁ Δ₂ : Segment.{uV, uF} T) : Prop :=
  Δ₁.IsLinked Δ₂ ∧ Disjoint Δ₁.support Δ₂.support

/-- The actual union and optional intersection supports. An empty intersection
is omitted from the replacement list. -/
def IsUnionIntersectionReplacement (Δ Γ U : Segment.{uV, uF} T)
    (I : Option (Segment.{uV, uF} T)) : Prop :=
  U.support = Δ.support ∪ Γ.support ∧
    match I with
    | none => Δ.support ∩ Γ.support = ∅
    | some J => J.support = Δ.support ∩ Γ.support

end Langlands.AllFieldBZ.LocalFieldPackage.TopologicalData.Segment
