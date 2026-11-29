import Langlands.AllFieldBZ.Representation.Classification.SegmentProductDatum
import Langlands.Representation.Smooth.IrreducibleGrothendieckProof

/-! The multiplicity-one triangularity needed for monomial spanning. -/

namespace Langlands.Aubert.LocalFieldGraded

open AllFieldBZ (LocalFieldPackage)
open AllFieldBZ.LocalFieldPackage.TopologicalData
open SmoothRep.FiniteLengthGrothendieckGroup
open SmoothRep.IrreducibleGrothendieckProof (factorMap)

universe u v

/-- In each positive rank, every irreducible class occurs with coefficient
one in an ordered product of segment socles whose other constituents are
strictly lower for a common well-founded relation. -/
def LocalFieldSegmentMonomialTriangularityStatement : Prop :=
  ∀ (K : LocalFieldPackage.{u}) (T : K.TopologicalData) (n : ℕ), 0 < n →
    letI := T.topology
    let C := GeneralLinear.IrreducibleIsoClass.{v,u} n K.Carrier
    ∃ r : C → C → Prop, WellFounded r ∧
      ∀ c : C, ∃ d : SegmentProductDatum.{max u v,u} T n,
        d.IsPrecedenceOrdered ∧ d.HasSegmentSocles ∧
          ∃ h : d.induced.HasFiniteLength,
            let m := factorMap (ofRepresentation d.induced h)
            m c = 1 ∧ ∀ c' : C, c' ≠ c → m c' ≠ 0 → r c' c

end Langlands.Aubert.LocalFieldGraded
