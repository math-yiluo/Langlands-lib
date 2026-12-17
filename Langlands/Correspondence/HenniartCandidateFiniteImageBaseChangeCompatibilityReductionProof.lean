import Langlands.Correspondence.HenniartCandidateFiniteImageBaseChangeRestrictedInputsReductionProof
import Langlands.TraceFormula.CyclicRegularInductionAtNonsplitPlacesProof
import Langlands.Galois.GaloisSemisimplificationProof
import Langlands.Galois.HarrisEvenGeometricMultiplicityStatement
import Langlands.Shimura.PEL.RightFrame.HarrisClozelAutomorphicOccurrenceEveryDatum
import Langlands.Shimura.PEL.RightFrame.HarrisCohomologicalTransferGaloisEveryDatumProof
import Langlands.Shimura.PEL.RightFrame.HarrisEvenGeometricMultiplicityPurityAssemblyProof
import Langlands.Shimura.Unitary.HarrisEvenOnePlaceDatum

namespace Langlands.Henniart

open Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

universe uK uW uV

/-- Candidate existence gives finite-image compatibility for every certified weak cyclic
base change. -/
theorem candidateFiniteImageBaseChangeCompatibilityReduction :
    CandidateFiniteImageBaseChangeCompatibilityReductionStatement.{uK, uW, uV} :=
  candidateFiniteImageBaseChangeRestrictedInputsReduction.{uK, uW, uV}
    (GaloisRepresentation.harris1998Multiplicity_of_evenGeometric
      (harrisEvenGeometricMultiplicityPurityAssembly.{0, 0}
        Shimura.FiniteUnitary.harrisEvenOnePlaceDatum
        clozelAutomorphicOccurrenceEveryDatum
        harrisCohomologicalTransferGaloisEveryDatum.{0})
      GaloisRepresentation.galoisSemisimplification)
    (TraceFormula.restrictedCyclicRegularInduction_of_nonsplitPlaces
      TraceFormula.cyclicRegularInductionAtNonsplitPlaces)

end Langlands.Henniart
