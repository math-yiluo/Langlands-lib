import Langlands.AllFieldBZ.Representation.Classification.SegmentProductDatum
import Langlands.AllFieldBZ.Representation.Derivative.Homogeneity

/-! Homogeneity of the mirabolic restriction of endpoint-separated segment products. -/

namespace Langlands.AllFieldBZ.Classification

open LocalFieldPackage.TopologicalData Langlands.AllFieldBZ.Derivative

universe uF uV

/-- The endpoint condition on a product of actual segment socles makes its
mirabolic restriction homogeneous for each nontrivial additive character. -/
def SegmentSocleProductHomogeneityStatement
    (F : LocalFieldPackage.{uF}) (T : F.TopologicalData) : Prop :=
  letI := T.topology
  ∀ (ψ : @HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier _ T.topology)
    (N : ℕ) (d : SegmentProductDatum.{uV,uF} T (N + 1)),
    d.HasSegmentSocles →
    (∀ i j : Fin d.length, i < j →
      (d.segments j).base ≠ ((d.segments i).last).twist 1) →
    IsHomogeneous T ψ ((generalLinearRestriction T N).obj d.induced)

end Langlands.AllFieldBZ.Classification
