import Langlands.Representation.RealReductive.CasselmanNilradicalQuotientProof
import Langlands.Representation.RealReductive.CentralCharacterAdmissibilityProof
import Langlands.Representation.RealReductive.InductionBasicProof
import Langlands.Representation.RealReductive.LanglandsDecompositionProof
import Langlands.Representation.RealReductive.LanglandsClassification.DiscreteSeriesRealizationFromMinimalExponentsProof
import Langlands.Representation.RealReductive.LanglandsClassification.ExtremalParabolicCoinvariantFromExponents
import Langlands.Representation.RealReductive.LanglandsClassification.LanglandsExhaustionFromCoinvariants
import Langlands.Representation.RealReductive.LanglandsClassification.TemperedOppositeCoefficientLimit
import Langlands.Representation.RealReductive.LanglandsClassification.TemperedOppositeIntertwining
import Langlands.Representation.RealReductive.LanglandsClassification.TemperedRealizationFromDiscreteSeriesInputs
import Langlands.Representation.RealReductive.UnitaryInductionTemperedProof

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Every irreducible admissible module for a group of inner type occurs as a Langlands quotient. -/
theorem langlandsQuotientExhaustive (R : RealReductiveGroup 𝔸 G) :
    LanglandsQuotientExhaustiveStatement.{u, v, w} R := by
  have hTempered (P : ParabolicPair R) :
      TemperedRealizationFromMinimalExponentsStatement.{u, v, w, max v w} P.zeroLevi :=
    temperedRealizationFromDiscreteSeriesInputs casselmanNilradicalQuotient unitaryInductionTempered
      (fun Q => discreteSeriesRealizationFromMinimalExponents Q.zeroLevi)
  have hCoinvariant : ExtremalParabolicCoinvariantStatement.{u, v, w} R :=
    extremalParabolicCoinvariantFromExponents
      langlandsDecomposition casselmanNilradicalQuotient centralCharacterAdmissibility hTempered
  exact langlandsExhaustionFromCoinvariants inductionBasicStatement
    (temperedOppositeIntertwining R) temperedOppositeCoefficientLimit hCoinvariant

end Langlands.RealReductive
