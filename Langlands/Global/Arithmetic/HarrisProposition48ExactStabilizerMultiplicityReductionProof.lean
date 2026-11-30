import Langlands.Global.Arithmetic.HarrisProposition48ExactStabilizerRestrictedMultiplicityReductionProof

/-!
# Proof of the reduction of Harris's Proposition 4.8 with multiplicity and B5

`Proposition48ExactStabilizerMultiplicityReductionStatement` as a corollary of
`proposition48ExactStabilizerRestrictedMultiplicityReduction`. The supercuspidal
descent B5 implies its restricted form B5r, and, with B5 in hand, the singleton
branch with multiplicity that takes B5 implies the restricted singleton branch that
takes B5r. So the conjunction of the inputs with B5 yields the conjunction with B5r.
-/

noncomputable section

universe uF uE uV uW

set_option autoImplicit false

namespace Langlands.Automorphic.Unramified

/-- The supercuspidal descent along cyclic base change B5 implies its restricted form
B5r: drop the second place `v'`, the place `w'` above it, the supercuspidality at `w'`
and the instance `IsUnramifiedAtInfinitePlaces F E`. -/
theorem restrictedCyclicWeakBaseChangeSupercuspidal_of_cyclicWeakBaseChangeSupercuspidal
    (h : CyclicWeakBaseChangeSupercuspidalStatement.{uF, uE, uV, uW}) :
    RestrictedCyclicWeakBaseChangeSupercuspidalStatement.{uF, uE, uV, uW} := by
  intro F E _ _ _ _ _ _ _ _ _ hprime v w hw _ _ _ _ r S T P hS hsc _ hbc
  exact h F E hprime v w hw r S T P hS hsc hbc

end Langlands.Automorphic.Unramified

namespace Langlands.Global.Harris

open Langlands.Automorphic.Unramified

/-- With B5 in hand, the singleton branch with multiplicity that takes B5 as its fifth
premise implies the restricted singleton branch with multiplicity, whose fifth premise
B5r is then not used. -/
theorem proposition48ExactStabilizerRestrictedMultiplicitySingletonBranch_of_singletonBranch
    (h : Proposition48ExactStabilizerMultiplicitySingletonBranchStatement.{uF, uV})
    (hB5 : CyclicWeakBaseChangeSupercuspidalStatement.{0, 0, uV, uV}) :
    Proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchStatement.{uF, uV} :=
  fun hThm12 hRigid hInv hDesc _ hB7r hBridge ↦ h hThm12 hRigid hInv hDesc hB5 hB7r hBridge

/-- The exact target `Proposition48ExactStabilizerMultiplicityReductionStatement`: the
twenty-two explicit inputs with the singleton branch with multiplicity that takes B5 and
with B5 itself imply `Proposition48ExactStabilizerSpacedStatement.{uF, 0, 0, 0, uV}`,
through the restricted reduction. -/
theorem proposition48ExactStabilizerMultiplicityReduction :
    Proposition48ExactStabilizerMultiplicityReductionStatement.{uF, uV} := by
  intro h
  obtain ⟨hRank, hNorm, hUntwist, hParam, hMackey, hMackeyInh, hParityInh, hDist, hPrime,
    hSingleton, hThm12, hRigid, hInv, hInd, hLift, hDesc, hWeak, hB5, hB6, hIsob, hB7r,
    hBridge⟩ := h
  exact proposition48ExactStabilizerRestrictedMultiplicityReduction
    ⟨hRank, hNorm, hUntwist, hParam, hMackey, hMackeyInh, hParityInh, hDist, hPrime,
      proposition48ExactStabilizerRestrictedMultiplicitySingletonBranch_of_singletonBranch
        hSingleton hB5,
      hThm12, hRigid, hInv, hInd, hLift, hDesc, hWeak,
      restrictedCyclicWeakBaseChangeSupercuspidal_of_cyclicWeakBaseChangeSupercuspidal hB5,
      hB6, hIsob, hB7r, hBridge⟩

end Langlands.Global.Harris
