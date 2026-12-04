import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourcePlancherelAssembly
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceSynthesisIsometryProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceSynthesisSurjectivityProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceCharacterInversionProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceCoefficientTransportProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceDensityTransportProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourcePairingTransportProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceProperPacketIntegrabilityProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceProperOrbitSymmetryProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceDegreeZeroCentralFinite
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalCuspidalFixedCoefficientLiftingProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalCuspidalCompactIwasawaFinitenessReduction
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalIwasawaCompactExistenceProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.GeneralLinearSourcePlancherelProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.GeneralLinearSourcePlancherelRealizationProof

/-! # Proof of the assembly of the source Plancherel theorems -/

universe u uV

namespace Langlands.HarishChandraSchwartz

/-- The rank induction and degree-zero operator laws give finiteness of the
actual span of discrete-series coefficients at each central character and level. -/
private theorem fixedCoefficientFiniteness_of_sourceSynthesis
    (h : RationalSourceSynthesisInputsStatement.{u, uV}) :
    RationalFixedCoefficientFinitenessStatement.{u, uV} :=
  rationalCuspidalCompactIwasawaFinitenessReduction rationalIwasawaCompactExistence
    (rationalSourceDegreeZeroCentralFiniteReduction (rationalSourceSynthesisReduction h).2)
    rationalCuspidalFixedCoefficientLifting

/-- The VI.3.1 continuity and VII.2.5 inverse-on-image assertions give the
source Plancherel conclusions. -/
theorem rationalSourcePlancherelReduction :
    RationalSourcePlancherelReductionStatement.{u, uV} := by
  intro hcont hinv
  have h : RationalSourceSynthesisInputsStatement.{u, uV} :=
    ⟨hcont, rationalSourceProperPacketIntegrability, hinv, rationalSourceProperOrbitSymmetry⟩
  have htransport : RationalSourceAssociationTransportStatement.{u, uV} :=
    ⟨rationalSourceCoefficientTransport, rationalSourceDensityTransport, rationalSourcePairingTransport⟩
  have hiso := rationalSourceSynthesisIsometryReduction hinv
  have hsurj := rationalSourceSynthesisSurjectivityReduction h
  have hchar := rationalSourceCharacterInversionReduction h htransport
  have hcoeff := fixedCoefficientFiniteness_of_sourceSynthesis h
  have horbit := hcoeff.orbitFiniteness
  have hGL := generalLinearSourcePlancherelReduction hcont hiso hinv hsurj hchar
  exact ⟨hiso, hinv, hsurj, hchar, hcoeff, horbit, hGL,
    generalLinearSourcePlancherelRealizationReduction hGL horbit⟩

end Langlands.HarishChandraSchwartz
