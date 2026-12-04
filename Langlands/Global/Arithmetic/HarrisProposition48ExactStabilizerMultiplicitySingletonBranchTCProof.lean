import Langlands.Global.Arithmetic.HarrisProposition48ExactStabilizerRestrictedMultiplicitySingletonBranchTCProof
import Langlands.Global.Arithmetic.HarrisProposition48ExactStabilizerMultiplicityReductionTCProof

/-!
# The totally complex exact-stabilizer singleton branch with multiplicity and B5

The totally complex supercuspidal descent premise B5 gives its restricted form B5r.
The totally complex restricted singleton branch then gives the desired solution.
-/

universe uF uV

set_option autoImplicit false

namespace Langlands.Global.Harris

open Langlands.Automorphic.Unramified

/-- The totally complex singleton branch of Harris's Proposition 4.8 with
multiplicity and B5, under the exact-stabilizer condition (4.12). -/
theorem proposition48ExactStabilizerMultiplicitySingletonBranchTC :
    Proposition48ExactStabilizerMultiplicitySingletonBranchTCStatement.{uF, uV} :=
  fun hThm12 hRigid hInv hDesc hB5 hB7r hBridge ↦
    proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchTC.{uF, uV}
      hThm12 hRigid hInv hDesc
      (restrictedCyclicWeakBaseChangeSupercuspidalTC_of_cyclicWeakBaseChangeSupercuspidalTC
        hB5)
      hB7r hBridge

end Langlands.Global.Harris
