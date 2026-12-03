import Langlands.Global.Arithmetic.HarrisProposition48DescentMultiplicityReduction
import Langlands.Global.Arithmetic.HenniartTwistingCharacterProof
import Langlands.Global.Arithmetic.HarrisProposition48DescentTwistReductionProof
import Langlands.Global.Arithmetic.HarrisProposition48DescentRestrictionCharactersProof
import Langlands.Global.Arithmetic.HarrisProposition48DescentPairPoleProof
import Langlands.Global.Arithmetic.HarrisProposition48DescentUntwistProof

set_option autoImplicit false

universe uF uV

namespace Langlands.Global.Harris

/-- Singleton descent selection using Harris's Theorem 1.2 with multiplicity. -/
theorem proposition48MultiplicitySingletonDescentSelectionTC :
    Proposition48MultiplicitySingletonDescentSelectionTCStatement.{uF, uV} := by
  intro theorem12 spectralRigidity stableDescent
  exact proposition48DescentMultiplicityReduction.{uF, uV}
    henniartTwistingCharacter
    (proposition48DescentTheorem12TwistReduction.{uF, uV} stableDescent)
    proposition48DescentRestrictionCharacters
    proposition48DescentPairPole
    proposition48DescentUntwist
    theorem12 spectralRigidity stableDescent

end Langlands.Global.Harris
