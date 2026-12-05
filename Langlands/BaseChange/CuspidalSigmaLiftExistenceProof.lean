import Langlands.BaseChange.CuspidalSigmaLiftReduction
import Langlands.BaseChange.SigmaDiscreteDescent
import Langlands.BaseChange.SigmaLiftSelfPairLFactor

/-!
# The supercuspidal σ-lift converse

The discrete-series descent and self-pair Euler identity give a
supercuspidal descent of the orbit product and determine its twist stabilizer.
-/

namespace Langlands.BaseChange

/-- The orbit product of a supercuspidal representation of exact period `s`
is a σ-lift of a supercuspidal representation with `s` norm-trivial self-twists. -/
theorem cuspidalSigmaLiftExistence.{u, v, uV, uW} :
    CuspidalSigmaLiftExistenceStatement.{u, v, uV, uW} :=
  cuspidalSigmaLiftExistence_of_descent_and_selfPair.{u, v, uV, uW}
    sigmaDiscreteDescent.{u, v, uV, max v uW}
    sigmaLiftSelfPairLFactor.{u, v, uV, max v uW}

end Langlands.BaseChange
