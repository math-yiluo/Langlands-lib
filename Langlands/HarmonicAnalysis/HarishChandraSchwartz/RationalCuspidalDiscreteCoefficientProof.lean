import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalCuspidalCentralProjectionFiniteProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalCuspidalRankZero
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSchwartzConstantTermConvergenceProof
import Langlands.BruhatTits.SpecialCompact.JointBasisProof

/-! # The cuspidal discrete-series coefficient equality

The actual central integral of the cuspidal Schwartz space equals the canonical sum of
discrete-series coefficient spaces at the given central character. The assembly uses
finite-dimensionality of projected cuspidal levels for the inclusion from the raw image.
-/

universe u uV

namespace Langlands.HarishChandraSchwartz

/-- Waldspurger VIII.4.2 with field universe `u` and representation-carrier
universe `max u uV`. -/
theorem rationalCuspidalDiscreteCoefficient :
    RationalCuspidalDiscreteCoefficientStatement.{u, uV} :=
  rationalCuspidalDiscreteCoefficient_of_joint
    BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence
    rationalSchwartzConstantTermConvergence
    rationalCuspidalCentralProjectionFinite

end Langlands.HarishChandraSchwartz
