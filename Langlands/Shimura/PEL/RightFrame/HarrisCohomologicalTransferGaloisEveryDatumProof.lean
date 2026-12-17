import Langlands.Shimura.PEL.RightFrame.HarrisCohomologicalTransferGaloisEveryDatumOfAdmissibleSignature
import Langlands.LinearAlgebra.IsolatedTraceProof
import Langlands.Shimura.PEL.RightFrame.DivisionCMRepresentabilityEveryDatumProof
import Langlands.Shimura.PEL.RightFrame.HarrisCohomologicalTransferIndexGaloisReductionProof
import Langlands.Galois.HarrisAlgebraicClosureNormalizationProof
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzLevelPurityProof
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularIsolationProof
import Langlands.Shimura.PEL.HarrisKottwitzIndexRealTestsProof
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularLefschetzProof
import Langlands.Shimura.Unitary.KottwitzRegularSphericalFundamentalLemmaProof
import Langlands.Shimura.Unitary.KottwitzRegularSimilitudeFundamentalLemmaOfCoreProof
import Langlands.BaseChange.Unitary.SimilitudeRegularFundamentalLemmaProof
import Langlands.BaseChange.Unitary.SimilitudeRegularUnitFundamentalLemmaProof

/-! # Galois representations of cohomological transfers via the real index tests -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

namespace Langlands.Shimura.KottwitzLocal
open Langlands.BaseChange.Unitary

private theorem regularMatching :
    RegularStableOrbitalMatchingOnAllStatement.{0, 0, 0, 0} :=
  regularSimilitudeSphericalFundamentalLemmaImpliesKottwitz
    (regularSimilitudeFundamentalLemmaOfCore.{0, 0, 0, 0}
      unramifiedSimilitudeRegularFundamentalLemma
      (fun F _ _ _ _ _ n _ =>
        unramifiedSimilitudeRegularUnitFundamentalLemma (F := F) (n := n))).1

end Langlands.Shimura.KottwitzLocal

universe wS wR uV

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open NumberField _root_.Algebra HarrisPolarizedWeilLevel

private theorem purityEveryDatum :
    CMHarrisLambdaLevelFrobeniusPurityEveryDatumStatement.{wS, wR} := by
  intro E F A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n D L _ _ _ _ _ τ₀ C
    preservation composition unitCoherence associativity comparison symmetry stability
    square universality dualityNaturality polarizationStability compatibility h htor q
    _ K _ _ W _ _ _ ρ existence geometry hRigid U
  exact cmHarrisLambdaLevelFrobeniusPurity.{wS, wR} D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid U

private theorem isolationEveryDatum :
    CMHarrisRegularSupportAutomorphicIsolationEveryDatumStatement := by
  intro E F A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n D L _ _ _ _ _ τ₀ C
    _ K _ _ W _ _ _ ρ U
  exact cmHarrisRegularSupportAutomorphicIsolation D C ρ U

private theorem indexRealTestsEveryDatum :
    HarrisKottwitzIndexRealTestsEveryDatumStatement := by
  intro E F A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n D L _ _ _ _ _ τ₀ C
    L' _ _ _ W _ _ _ ρ
  exact KottwitzReal.harrisKottwitzIndexRealTests.{0, 0, 0, 0, 0} D C ρ

/-- The Galois representation of a cohomological transfer on every Harris CM datum. -/
theorem harrisCohomologicalTransferGaloisEveryDatum :
    HarrisCohomologicalTransferGaloisEveryDatumStatement.{uV} :=
  harrisCohomologicalTransferGaloisEveryDatum_of_admissibleSignature.{uV}
    (harrisCohomologicalTransferIndexGaloisReduction.{0, 0, uV}
      divisionCMRepresentabilityEveryDatum
      cmHarrisKottwitzRegularSupportLefschetzAutomorphicTraceEveryDatum.{0, 0}
      purityEveryDatum.{0, 0} isolationEveryDatum indexRealTestsEveryDatum
      KottwitzLocal.regularMatching
      Langlands.LinearAlgebra.boundedGradedIsolatedTrace.{0, 0}
      Langlands.GaloisRepresentation.harrisAlgebraicClosureNormalization.{uV, 0, 0})

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
