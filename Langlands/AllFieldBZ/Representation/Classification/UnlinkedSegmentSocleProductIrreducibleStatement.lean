import Langlands.AllFieldBZ.Representation.Classification.SegmentProductDatum

/-! Irreducibility of the products of pairwise unlinked segment socles. -/

namespace Langlands.AllFieldBZ.Classification

open LocalFieldPackage.TopologicalData

universe uF uV

/-- A supplied product of mutually unlinked segment socles is irreducible. -/
def UnlinkedSegmentSocleProductIrreducibleStatement
    (F : LocalFieldPackage.{uF}) (T : F.TopologicalData) : Prop :=
  letI := T.topology
  ∀ (n : ℕ) (d : SegmentProductDatum.{uV,uF} T n), d.HasSegmentSocles →
    (∀ i j, ¬ (d.segments i).IsLinked (d.segments j)) → d.induced.IsIrreducible

end Langlands.AllFieldBZ.Classification
