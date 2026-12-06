import Langlands.Representation.NormalizedIntertwining.Archimedean.GenericSegmentInputs
import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinedIntertwiningAtPoint
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedHolomorphy

/-!
# Reduction of the archimedean generic segment image to discrete series data

Mœglin–Waldspurger (1989), §I.11, pp. 640–642, for `F = ℝ` and `F = ℂ`: the assertions
before the Proposition (`GenericSegmentImageStatement`) follow from holomorphy for tempered
blocks (§I.1 (2)), Lemma I.8 (ii) for discrete series blocks, Proposition I.9 for the
products of segment quotients, the existence of blocks realizing the segment quotients and
the compatibility of the normalized operators with induction in stages. See the paired
Markdown.
-/

namespace Langlands.NormalizedIntertwining.Archimedean

/-- The assertions of MW §I.11 before the Proposition, for `GL_N(ℝ)` and `GL_N(ℂ)`, follow
from holomorphy for tempered blocks, the discrete series segment diagram, irreducibility of
the products of segment quotients, the existence of blocks realizing the segment quotients
and pointwise compatibility with induction in stages. -/
def GenericSegmentImageReductionStatement : Prop :=
  TemperedHolomorphyStatement →
  DiscreteSeriesSegmentDiagramStatement →
  SegmentHeadProductIrreducibleStatement →
  SegmentQuotientExistenceStatement →
  RefinedIntertwiningAtPointStatement →
  GenericSegmentImageStatement

end Langlands.NormalizedIntertwining.Archimedean
