import Langlands.Correspondence.HenniartCandidateExistenceRestrictedCyclicProof
import Langlands.Automorphic.Unramified.RestrictedCyclicStableDescentProof
import Langlands.Automorphic.Unramified.CyclicSupercuspidalDescentPairOrders
import Langlands.Automorphic.Unramified.RestrictedTowerBaseChangeHeckeComponentProof
import Langlands.Automorphic.Unramified.RestrictedCyclicWeakBaseChangeComplexPlaceProof
import Langlands.TraceFormula.CyclicRegularInductionAtNonsplitPlacesProof
import Langlands.Galois.GaloisSemisimplificationProof
import Langlands.Galois.HarrisEvenGeometricMultiplicityStatement
import Langlands.Shimura.Unitary.HarrisEvenOnePlaceDatum
import Langlands.Shimura.PEL.RightFrame.HarrisClozelAutomorphicOccurrenceEveryDatum
import Langlands.Shimura.PEL.RightFrame.HarrisEvenGeometricMultiplicityPurityAssemblyProof
import Langlands.Shimura.PEL.RightFrame.HarrisCohomologicalTransferGaloisEveryDatumProof

/-! # Local candidate existence for Henniart's construction -/

set_option autoImplicit false

universe uK uW uV uE uQ

namespace Langlands.Henniart

open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

/-- **Candidate existence** (Henniart 2000, Théorème 3.1 with §§3.7–3.8). For every prime
`p`, every `p`-adic field `K` and every homomorphism from the absolute Galois group of `K`
to a finite group, there is a candidate in Henniart's sense, at independent field,
Weil-carrier, supercuspidal-carrier, local-constant and quotient universes. The geometric
endpoint of Harris's Theorem 1.2 with multiplicity for CM fields in universe `0` comes from
Clozel's construction; semisimplification turns it into Theorem 1.2 with multiplicity, and
`candidateExistenceRestrictedCyclic` combines it with the five restricted cyclic transfer
inputs. -/
theorem candidateExistence : CandidateExistenceStatement.{uK, uW, uV, uE, uQ} :=
  candidateExistenceRestrictedCyclic.{uK, uW, uV, 0, uE, uQ}
    (GaloisRepresentation.harris1998Multiplicity_of_evenGeometric.{0, 0, 0}
      (harrisEvenGeometricMultiplicityPurityAssembly.{0, 0}
        Shimura.FiniteUnitary.harrisEvenOnePlaceDatum
        clozelAutomorphicOccurrenceEveryDatum
        harrisCohomologicalTransferGaloisEveryDatum.{0})
      GaloisRepresentation.galoisSemisimplification.{0, 0, 0})
    (TraceFormula.restrictedCyclicRegularInduction_of_nonsplitPlaces.{0, 0, 0, 0}
      TraceFormula.cyclicRegularInductionAtNonsplitPlaces.{0, 0, 0, 0})
    Automorphic.Unramified.restrictedCyclicStableDescent.{0, 0, 0, 0}
    Automorphic.Unramified.restrictedCyclicWeakBaseChangeSupercuspidal_by_pairOrders.{0, 0, 0, 0}
    Automorphic.Unramified.restrictedTowerBaseChangeHeckeComponent.{0, 0, 0, 0}
    Automorphic.Unramified.restrictedCyclicWeakBaseChangeComplexPlace.{0, 0, 0, 0}

end Langlands.Henniart
