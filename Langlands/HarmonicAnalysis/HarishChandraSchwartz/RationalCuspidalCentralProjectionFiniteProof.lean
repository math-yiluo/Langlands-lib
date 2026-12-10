import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceComponentContinuityProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceDegreeZeroCentralFinite
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceProperOrbitSymmetryProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceProperPacketIntegrabilityProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceSynthesisInverseProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceSynthesisReductionProof

universe u

namespace Langlands.HarishChandraSchwartz

/-- Waldspurger VIII.4.1 on actual rational points. At each compact open level, the
central integral image of cuspidal Schwartz functions is the carrier of a
finite-dimensional complex subspace. -/
theorem rationalCuspidalCentralProjectionFinite :
    RationalCuspidalCentralProjectionFiniteStatement.{u} :=
  rationalSourceDegreeZeroCentralFiniteReduction
    (rationalSourceSynthesisReduction.{u, u}
      ⟨rationalSourceComponentContinuity, rationalSourceProperPacketIntegrability,
        rationalSourceSynthesisInverse, rationalSourceProperOrbitSymmetry⟩).2

end Langlands.HarishChandraSchwartz
