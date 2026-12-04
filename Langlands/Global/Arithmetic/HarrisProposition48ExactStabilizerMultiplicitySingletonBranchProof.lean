import Langlands.Global.Arithmetic.HarrisProposition48ExactStabilizerRestrictedMultiplicitySingletonBranchProof
import Langlands.Global.Arithmetic.HarrisProposition48ExactStabilizerMultiplicityReductionProof

/-!
# The exact-stabilizer singleton branch with multiplicity and B5

The unrestricted supercuspidal descent premise B5 gives its restricted form B5r.
The restricted singleton branch then gives the desired solution.
-/

universe uF uV

set_option autoImplicit false

namespace Langlands.Global.Harris

open Langlands.Automorphic.Unramified

/-- The singleton branch of Harris's Proposition 4.8 with multiplicity and B5,
under the exact-stabilizer condition (4.12). -/
theorem proposition48ExactStabilizerMultiplicitySingletonBranch :
    Proposition48ExactStabilizerMultiplicitySingletonBranchStatement.{uF, uV} :=
  fun hThm12 hRigid hInv hDesc hB5 hB7r hBridge ↦
    proposition48ExactStabilizerRestrictedMultiplicitySingletonBranch.{uF, uV}
      hThm12 hRigid hInv hDesc
      (restrictedCyclicWeakBaseChangeSupercuspidal_of_cyclicWeakBaseChangeSupercuspidal
        hB5)
      hB7r hBridge

end Langlands.Global.Harris
