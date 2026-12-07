import Langlands.Correspondence.Laumon.FourierFiniteCyclesReduction
import Langlands.Correspondence.Laumon.FourierTraitRestrictionProof
import Langlands.Correspondence.Laumon.VanishingCyclesNaturalProperExchangeProof
import Langlands.Correspondence.Laumon.FiniteFourierChartAcyclicityProof
import Langlands.Correspondence.Laumon.PerverseFiniteTraitVanishingDegree
import Langlands.Correspondence.Laumon.TrivialCharacterFiniteChartAcyclicityProof

/-!
# Vanishing cycles of the Fourier transform at a finite target point

Proof of `FourierFiniteVanishingCyclesStatement` (Laumon 1987, (2.3.2) and Proposition
(2.3.2.1); SGA 7 XIII (2.1.7.1)): the reduction `fourierFiniteVanishingCyclesReduction`
applied to the proofs of its five input statements.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- **Vanishing cycles of the transform at a finite target point** (Laumon 1987, Proposition
(2.3.2.1) and the exact sequence of (2.3.2), pp. 159–160). -/
theorem fourierFiniteVanishingCycles : FourierFiniteVanishingCyclesStatement.{u} :=
  fourierFiniteVanishingCyclesReduction arithmeticFourierTraitRestriction
    vanishingCyclesNaturalProperExchange finiteFourierChartAcyclicity
    perverseFiniteTraitVanishingDegree trivialCharacterFiniteChartAcyclicity

end Langlands.Henniart.Laumon
