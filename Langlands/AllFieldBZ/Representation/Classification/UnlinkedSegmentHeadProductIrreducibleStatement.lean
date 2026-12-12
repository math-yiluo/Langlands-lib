import Langlands.AllFieldBZ.Representation.Classification.SegmentProductDatum

/-! # Irreducibility of normalized products of unlinked special representations -/

namespace Langlands.AllFieldBZ.Classification

open LocalFieldPackage.TopologicalData

/-- The sufficient direction of Kudla's Theorem 1.2.5(d) for the irreducible
quotients of increasing segment inductions, over nonarchimedean local fields. -/
def UnlinkedSegmentHeadProductIrreducibleStatement : Prop :=
  ∀ (F : LocalFieldPackage) (T : F.TopologicalData),
    letI := T.topology
    ∀ (n : ℕ), 0 < n → ∀ d : SegmentProductDatum.{0,0} T n,
      (∀ i, T.IsSegmentHead (d.segments i) (d.blocks i)) →
      (∀ i j, ¬ (d.segments i).IsLinked (d.segments j)) →
      d.induced.IsIrreducible

end Langlands.AllFieldBZ.Classification
