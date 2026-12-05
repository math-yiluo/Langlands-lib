import Langlands.Representation.NormalizedIntertwining.GenericSegmentImage
import Langlands.Representation.NormalizedIntertwining.GenericSegmentInputs
import Langlands.Representation.NormalizedIntertwining.LanglandsQuotientImage
import Langlands.Representation.NormalizedIntertwining.RefinedIntertwiningAtPoint
import Langlands.Representation.NormalizedIntertwining.TemperedHolomorphy

/-!
# Reduction of the image theorem for a generic segment

In Mœglin and Waldspurger §I.11, the generic segment is refined into
square-integrable blocks. The diagram for the refined list realizes the
intertwining image via a nonzero map from the irreducible product of segment heads.
-/

namespace Langlands.NormalizedIntertwining

universe uF uV

/-- The image assertion of MW §I.11 follows from the square-integrable segment diagram,
irreducibility of the product of shifted segment heads, holomorphy for tempered
blocks, the Langlands quotient description and pointwise compatibility with
induction in stages. -/
def GenericSegmentImageReductionStatement : Prop :=
  SquareIntegrableSegmentDiagramStatement.{uF, uV} →
  SegmentHeadProductIrreducibleStatement.{uF, uV} →
  TemperedHolomorphyStatement.{uF, uV} →
  LanglandsQuotientImageStatement.{uF, uV} →
  RefinedIntertwiningAtPointStatement.{uF, uV} →
  GenericSegmentImageStatement.{uF, uV}

end Langlands.NormalizedIntertwining
