import Langlands.Representation.RealReductive.SemiregularOrbitalDescentReduction
import Langlands.Representation.RealReductive.CartanCentralizerDescentProof
import Langlands.Representation.RealReductive.RankOneCentralizerMeasure
import Langlands.Representation.RealReductive.CayleySignedDenominatorProof

/-! # Simultaneous descent at a semiregular element -/

namespace Langlands.RealReductive

universe u v

/-- The two regular Cartan germs arise from a single rank-one test function. -/
theorem semiregularOrbitalDescent : SemiregularOrbitalDescentStatement.{u,v} :=
  semiregularOrbitalDescentReduction.{u,v}
    cartanCentralizerDescent.{u,v}
    rankOneCentralizerMeasure.{u,v}
    cayleySignedDenominator.{u,v}

end Langlands.RealReductive
