import Langlands.Global.Arithmetic.HarrisProposition48ExactStabilizerRestrictedMultiplicityReductionTCProof

/-!
# Proof of the totally complex reduction of Harris's Proposition 4.8 with multiplicity and B5

`Proposition48ExactStabilizerMultiplicityReductionTCStatement` as a corollary of
`proposition48ExactStabilizerRestrictedMultiplicityReductionTC`. The totally complex
form of B5 implies the totally complex form of B5r, and, with it in hand, the totally
complex singleton branch with multiplicity that takes B5 implies the totally complex
restricted singleton branch that takes B5r.
-/

noncomputable section

universe uF uE uV uW

set_option autoImplicit false

namespace Langlands.Automorphic.Unramified

/-- The totally complex form of B5 implies the totally complex form of B5r: drop the
second place `v'`, the place `w'` above it and the supercuspidality at `w'`. -/
theorem restrictedCyclicWeakBaseChangeSupercuspidalTC_of_cyclicWeakBaseChangeSupercuspidalTC
    (h : CyclicWeakBaseChangeSupercuspidalTCStatement.{uF, uE, uV, uW}) :
    RestrictedCyclicWeakBaseChangeSupercuspidalTCStatement.{uF, uE, uV, uW} := by
  intro F E _ _ _ _ _ _ _ _ _ hprime v w hw _ _ _ _ r S T P hS hsc _ hbc
  exact h F E hprime v w hw r S T P hS hsc hbc

end Langlands.Automorphic.Unramified

namespace Langlands.Global.Harris

open Langlands.Automorphic.Unramified

/-- With the totally complex form of B5 in hand, the totally complex singleton branch
with multiplicity that takes it as its fifth premise implies the totally complex
restricted singleton branch with multiplicity, whose fifth premise (the totally complex
form of B5r) is then not used. -/
theorem proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchTC_of_singletonBranchTC
    (h : Proposition48ExactStabilizerMultiplicitySingletonBranchTCStatement.{uF, uV})
    (hB5 : CyclicWeakBaseChangeSupercuspidalTCStatement.{0, 0, uV, uV}) :
    Proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchTCStatement.{uF, uV} :=
  fun hThm12 hRigid hInv hDesc _ hB7r hBridge ↦ h hThm12 hRigid hInv hDesc hB5 hB7r hBridge

/-- The exact target `Proposition48ExactStabilizerMultiplicityReductionTCStatement`: the
twenty-two explicit inputs, in their totally complex forms where the statement says so,
with the totally complex singleton branch with multiplicity that takes B5 and with the
totally complex form of B5 itself, imply
`Proposition48ExactStabilizerSpacedStatement.{uF, 0, 0, 0, uV}`, through the totally
complex restricted reduction. -/
theorem proposition48ExactStabilizerMultiplicityReductionTC :
    Proposition48ExactStabilizerMultiplicityReductionTCStatement.{uF, uV} := by
  intro h
  obtain ⟨hRank, hNorm, hUntwist, hParam, hMackey, hMackeyInh, hParityInh, hDist, hPrime,
    hSingleton, hThm12, hRigid, hInv, hInd, hLift, hDesc, hWeak, hB5, hB6, hIsob, hB7r,
    hBridge⟩ := h
  exact proposition48ExactStabilizerRestrictedMultiplicityReductionTC
    ⟨hRank, hNorm, hUntwist, hParam, hMackey, hMackeyInh, hParityInh, hDist, hPrime,
      proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchTC_of_singletonBranchTC
        hSingleton hB5,
      hThm12, hRigid, hInv, hInd, hLift, hDesc, hWeak,
      restrictedCyclicWeakBaseChangeSupercuspidalTC_of_cyclicWeakBaseChangeSupercuspidalTC hB5,
      hB6, hIsob, hB7r, hBridge⟩

end Langlands.Global.Harris
