import Langlands.Endoscopy.Nonstandard.NgoFullLeviProof
import Langlands.Endoscopy.Nonstandard.NgoRealizationStepsProof
import Langlands.Endoscopy.Nonstandard.LaurentHalfProof
import Langlands.Endoscopy.Nonstandard.PairedFrameProof
import Langlands.Endoscopy.Nonstandard.PairedDiscriminantProof
import Langlands.Endoscopy.Nonstandard.PairedHaarTransportProof

namespace Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures

/-- Ngô's nonstandard fundamental lemma implies the Laurent identity at the full
Levi pair for the prescribed diagrams and every pair of measure systems. -/
theorem ngoFullLevi : NgoFullLeviStatement :=
  ngoFullLeviReduction
    (laurentRealizationSteps laurentHalf pairedFrame pairedDiscriminant pairedHaarTransport)

end Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures
