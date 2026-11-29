import Langlands.AllFieldBZ.Representation.Classification.SegmentProductDatum

/-! Existence and uniqueness of the actual socle of an ordered segment product. -/

namespace Langlands.AllFieldBZ.Classification

open LocalFieldPackage.TopologicalData Langlands.GeneralLinear

universe uF uV

/-- Every precedence-ordered product of actual segment socles possesses a
strong irreducible socle, unique as a subrepresentation. -/
def OrderedSegmentProductSocleStatement
    (F : LocalFieldPackage.{uF}) (T : F.TopologicalData) : Prop :=
  letI := T.topology
  ∀ (n : ℕ) (d : SegmentProductDatum.{uV,uF} T n),
    d.IsPrecedenceOrdered → d.HasSegmentSocles →
    ∃ π : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear n F.Carrier), d.IsZelevinskySocle π

end Langlands.AllFieldBZ.Classification
