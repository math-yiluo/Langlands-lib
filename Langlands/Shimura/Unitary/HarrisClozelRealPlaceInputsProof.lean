import Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs
import Langlands.Representation.RealReductive.Bridge.ClozelComplexTestReductionProof
import Langlands.Representation.RealReductive.Bridge.ClozelNoncompactPairReductionProof
import Langlands.Representation.RealReductive.Bridge.ClozelCompactPairReductionProof
import Langlands.Representation.RealReductive.TwistedEulerPoincareFunctionProof
import Langlands.Representation.RealReductive.TwistedEulerPoincareValueProof
import Langlands.Representation.RealReductive.EulerPoincareOrbitalProof

namespace Langlands.Shimura.ClozelRealPlace

open Langlands.RealReductive Langlands.RealReductive.Bridge

/-- The real-place test pairs for both signatures in Clozel's descent. -/
theorem harrisClozelRealPlaceInputs : HarrisClozelRealPlaceInputs := by
  intro n
  have test : ClozelComplexTestStatement n :=
    clozelComplexTestReduction n (twistedEulerPoincareFunction.{0, 0} n)
      (twistedEulerPoincareValue.{0, 0} n)
  exact ⟨clozelNoncompactPairReduction n test
    (eulerPoincareOrbital.{0, 0, 0, 0} (clozelNoncompactUnitary n)),
    clozelCompactPairReduction n test⟩

end Langlands.Shimura.ClozelRealPlace
