import Langlands.AllFieldBZ.Representation.Classification.SegmentProductDatum
import Langlands.LocalField.LocalFieldData

namespace Langlands.AllFieldBZ.Classification

/-- Necessary nonlinkage condition for irreducible products of segment heads. -/
def IrreducibleSegmentHeadProductUnlinkedStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F],
    let T : (LocalFieldPackage.ofField F).TopologicalData := LocalFieldData.ofInstances F
    letI := T.topology
    ∀ (n : ℕ) (d : T.SegmentProductDatum.{0,0} n),
      (∀ i, T.IsSegmentHead (d.segments i) (d.blocks i)) →
      d.induced.IsIrreducible →
      ∀ i j, ¬ (d.segments i).IsLinked (d.segments j)

end Langlands.AllFieldBZ.Classification
