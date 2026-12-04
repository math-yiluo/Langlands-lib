import Langlands.Global.Arithmetic.HarrisProposition48ExactStabilizerMultiplicitySingletonReductionProof
import Langlands.Global.Arithmetic.HarrisProposition48RegularHighestWeightProof
import Langlands.Global.Arithmetic.HarrisProposition48MultiplicitySingletonDescentSelectionProof

/-!
# The restricted exact-stabilizer singleton branch with multiplicity

The proof applies the singleton reduction to regular highest weight from the
induced complex-place parameters and to the totally complex descent selection.
-/

universe uF uV

set_option autoImplicit false

namespace Langlands.Global.Harris

/-- The restricted singleton branch of Harris's Proposition 4.8 with multiplicity,
under the exact-stabilizer condition (4.12). -/
theorem proposition48ExactStabilizerRestrictedMultiplicitySingletonBranch :
    Proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchStatement.{uF, uV} :=
  proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchReduction.{uF, uV}
    proposition48InducedParameterRegularHighestWeight.{uF}
    proposition48MultiplicitySingletonDescentSelectionTC.{uF, uV}

end Langlands.Global.Harris
