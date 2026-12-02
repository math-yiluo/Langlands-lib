import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalDiscreteCoefficientCuspLift
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSchwartzConstantTermConvergenceProof
import Langlands.BruhatTits.SpecialCompact.JointBasisProof

/-! # Same-level lifting of discrete-series coefficients to the cuspidal Schwartz space

The proof of `RationalCuspidalFixedCoefficientLiftingStatement`, the level-preserving inclusion
used in Waldspurger VIII.5: for a discrete-series class `ω` with central character `χ` on the
image `A_G(F)` of a split component and with nonzero `H`-fixed vectors, every `H`-bi-invariant
coefficient of the canonical representative of `ω` is the central integral `p_χ(φ)` of an
`H`-bi-invariant cuspidal Schwartz function `φ`. It applies the reduction
`DiscreteCoefficientCuspLift.rationalCuspidalFixedCoefficientLifting_of_joint` to the published
proofs `BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence` (a special compact subgroup
with its simultaneous standard basis) and `rationalSchwartzConstantTermConvergence` (radical
convergence of all Schwartz functions).
-/

universe u uV

namespace Langlands.HarishChandraSchwartz

/-- **Same-level coefficient lifting** (the inclusion of Waldspurger VIII.5, printed p. 332):
the proposition `RationalCuspidalFixedCoefficientLiftingStatement` holds, with independent
field universe `u` and representation-carrier universe `uV`. Each `H`-bi-invariant coefficient
of the canonical representative of a class in `discreteSeriesCentralFixed` lies in the raw level
image `rationalCuspidalCentralLevelImage` at the same compact open subgroup `H`. -/
theorem rationalCuspidalFixedCoefficientLifting :
    RationalCuspidalFixedCoefficientLiftingStatement.{u, uV} :=
  DiscreteCoefficientCuspLift.rationalCuspidalFixedCoefficientLifting_of_joint
    BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence
    rationalSchwartzConstantTermConvergence

end Langlands.HarishChandraSchwartz
