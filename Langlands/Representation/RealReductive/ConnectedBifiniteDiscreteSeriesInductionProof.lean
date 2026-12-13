import Langlands.Representation.RealReductive.ConnectedBifiniteInductionReductionProof
import Langlands.Representation.RealReductive.CoefficientAsymptoticsProof
import Langlands.Representation.RealReductive.LanglandsClassification.DiscreteSeriesRealizationReductionProof
import Langlands.Representation.RealReductive.CasselmanNilradicalQuotientReductionProof
import Langlands.Representation.RealReductive.OsborneFiniteGenerationProof
import Langlands.Representation.RealReductive.SubquotientGlobalizationProof
import Langlands.Representation.RealReductive.ChamberExpansionVanishingProof
import Langlands.Representation.RealReductive.AlgebraicSubquotientTheoremProof

/-! # Infinitesimal induction for a connected group with compact centre -/

namespace Langlands.RealReductive

universe u v w

/-- Knapp, Theorem 8.53(a) to (c), for bifinite coefficients and the canonical
Harish-Chandra module, with the inducing representation in universe `w`. -/
theorem connectedBifiniteDiscreteSeriesInduction :
    ConnectedBifiniteDiscreteSeriesInductionStatement.{u,v,w} :=
  connectedBifiniteInductionReduction coefficientAsymptotics
    (casselmanNilradicalQuotientReduction osborneFiniteGeneration
      algebraicSubquotientTheorem.{u,v,w,w} subquotientGlobalization
      chamberExpansionVanishing coefficientAsymptotics)
    (discreteSeriesRealizationReduction coefficientAsymptotics algebraicSubquotientTheorem.{u,v,w,0})

end Langlands.RealReductive
