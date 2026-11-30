import Langlands.Global.AdelicSquareIntegrableInducedSiegelDecayProof
import Langlands.Global.AdelicTopSquareIntegrableChamberDecay

/-! # Chamber and norm-one Siegel decay of full-group square-integrable forms

The full-group chamber estimate is the case `J = 𝓕.top` of the ambient estimate
`squareIntegrableInducedFormAmbientDecay`. Through `topSquareIntegrableNormOneDecayReduction`
it gives rapid logarithmic decay on every norm-one Siegel set, and with it the test input of
`properEisensteinPairingRegularityReduction`.
-/

set_option autoImplicit false

namespace Langlands.Global

/-- Every square-integrable inducing form for the full parabolic has rapid logarithmic decay,
relative to the square root of the Siegel modulus, on the ambient weak simple-root chambers,
uniformly for right factors in a compact set. -/
theorem topSquareIntegrableChamberDecay : TopSquareIntegrableChamberDecayStatement := by
  intro F _ _ G _ _ _ fam K hK N d rho hsmooth hcalc hMax hN hrho ψ hψ T₀ j hsetup
  exact squareIntegrableInducedFormAmbientDecay F G fam.connectedReductive K rho hsmooth hcalc
    hMax hrho hN fam hK fam.top ψ hψ T₀ j hsetup

/-- Every square-integrable inducing form for the full parabolic has rapid logarithmic decay,
relative to the square root of the minimal-parabolic modulus, on every norm-one Siegel set. -/
theorem topSquareIntegrableNormOneSiegelDecay : TopSquareIntegrableNormOneSiegelDecayStatement :=
  topSquareIntegrableNormOneDecayReduction topSquareIntegrableChamberDecay

/-- The tested norm-one pairing requirements of the proper Eisenstein orthogonality reduction
follow from the meromorphic continuation and unitary exponent statements alone. -/
def ProperEisensteinPairingRegularityFromContinuationStatement : Prop :=
  EisensteinMeromorphicContinuationStatement.{0} → EisensteinUnitaryExponentStatement →
    ProperEisensteinPairingRegularityStatement

/-- The order-zero test decay input of `properEisensteinPairingRegularityReduction` is
discharged by `topSquareIntegrableNormOneSiegelDecay`. -/
theorem properEisensteinPairingRegularity_of_continuation :
    ProperEisensteinPairingRegularityFromContinuationStatement := fun hMero hExp =>
  properEisensteinPairingRegularityReduction hMero hExp topSquareIntegrableNormOneSiegelDecay

end Langlands.Global
