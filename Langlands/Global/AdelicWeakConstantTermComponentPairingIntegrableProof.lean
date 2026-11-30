import Langlands.Global.AdelicSquareIntegrableInducedSiegelDecayProof
import Langlands.Global.AdelicSquareIntegrableInducedSiegelDecayReduction
import Langlands.Global.AdelicWeakConstantTermLeviTemperedProof

/-! # Absolute convergence of Levi pairings with unitary constant-term components -/

namespace Langlands.Global

/-- Each unitary component in the given automorphic exponent decomposition of the constant term
of a log-square-integrable automorphic form has an absolutely convergent Levi pairing at every
positive split point with a square-integrable inducing form for the same maximal Iwasawa compact. -/
theorem weakConstantTermComponentPairingIntegrable :
    WeakConstantTermComponentPairingIntegrableStatement :=
  weakConstantTermComponentPairingIntegrable_of_leviEstimates
    (squareIntegrableInducedFormLeviSchwartz_of_siegelDecay
      squareIntegrableInducedFormSiegelDecay)
    weakConstantTermLeviTempered

end Langlands.Global
