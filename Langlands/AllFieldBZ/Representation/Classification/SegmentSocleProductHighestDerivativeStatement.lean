import Langlands.AllFieldBZ.Representation.Classification.SegmentProductDatum
import Langlands.AllFieldBZ.Representation.Derivative.Iteration

/-! The actual highest derivative of a product of segment socles. -/

open CategoryTheory

namespace Langlands.AllFieldBZ.Classification

open LocalFieldPackage.TopologicalData

universe uF uV

/-- The highest derivative of a product of segment socles: no derivative of
order above `λ` is nonzero, the order-`λ` derivative is isomorphic to the
product of the `⟨Δ_i⁻⟩` (original order, singletons omitted), and it is
one-dimensional when every segment is a singleton. -/
def SegmentSocleProductHighestDerivativeStatement
    (F : LocalFieldPackage.{uF}) (T : F.TopologicalData) : Prop :=
  letI := T.topology
  ∀ (ψ : @HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier _ T.topology)
    (n : ℕ) (d : SegmentProductDatum.{uV, uF} T n),
    d.HasSegmentSocles →
    ∀ (k : ℕ) (hk : k ≤ n), k = ∑ i, (d.segments i).rank →
      (∀ (j : ℕ) (hj : j ≤ n), k < j →
        Subsingleton
          ((Derivative.generalLinearDerivative.{uF, max uF uV} T ψ n j hj).obj d.induced)) ∧
      (∃ d' : SegmentProductDatum.{uV, uF} T (n - k),
        List.ofFn d'.segments =
          (List.ofFn d.segments).filterMap (fun Δ =>
            if h : 2 ≤ Δ.length then
              some (⟨Δ.base, Δ.length - 1, by omega⟩ : Segment.{uV, uF} T)
            else none) ∧
        d'.HasSegmentSocles ∧
        Nonempty
          ((Derivative.generalLinearDerivative.{uF, max uF uV} T ψ n k hk).obj d.induced ≅
            d'.induced)) ∧
      ((∀ i, (d.segments i).length = 1) →
        Module.finrank ℂ
          ((Derivative.generalLinearDerivative.{uF, max uF uV} T ψ n k hk).obj d.induced) = 1)

end Langlands.AllFieldBZ.Classification
