import Langlands.Global.Arithmetic.HarrisProposition48ExactStabilizerRestrictedMultiplicityReductionProof
import Langlands.Global.Arithmetic.HarrisProposition48AuxiliaryExactStabilizerSpacedReductionStatement

/-!
# Proof that the totally complex restricted multiplicity inputs imply the one-place spaced Proposition 4.8

The one-place induction
`Proposition48Problem.hasParameterSolution_of_isAuxiliaryExactStabilizerValid_of_isSpaced`
(module `HarrisProposition48ExactStabilizerRestrictedMultiplicityReductionProof`), with its
branch hypothesis supplied by the totally complex singleton and prime branches with
multiplicity, gives a solution with complex-place parameters, which is in particular a
solution.
-/

universe uF uV

set_option autoImplicit false

namespace Langlands.Global.Harris

/-- The twenty-two inputs of the totally complex restricted exact-stabilizer reduction with
multiplicity imply Harris's Proposition 4.8 for the one-place problems with (4.12), even
real degree and weights at distance at least two. -/
theorem proposition48AuxiliaryExactStabilizerSpacedRestrictedReductionTC :
    Proposition48AuxiliaryExactStabilizerSpacedRestrictedReductionTCStatement.{uF, uV} := by
  intro h Q hQ hQs
  obtain ⟨hRank, hNorm, hUntwist, hParam, hMackey, hMackeyInh, hParityInh, hDist, hPrime,
    hSingleton, hThm12, hRigid, hInv, hInd, hLift, hDesc, hWeak, hB5r, hB6, hIsob, hB7r,
    hBridge⟩ := h
  have hpar : Q.HasParameterSolution.{uF, uV} := by
    refine Proposition48Problem.hasParameterSolution_of_isAuxiliaryExactStabilizerValid_of_isSpaced
      hRank hNorm hUntwist hParam hMackey hMackeyInh hParityInh ?_ Q hQ hQs
    intro P D hP hPs hD hcard hchildren
    rcases hcard with h1 | hp
    · exact hSingleton hThm12 hRigid hInv hDesc hB5r hB7r hBridge P D hP hPs hD h1 hchildren
    · exact hPrime hThm12 hRigid hInv hInd hLift hWeak hB7r hBridge P D hP hPs hD hp
        (hDist hB6 hIsob hRigid P D hP hD hp) hchildren
  obtain ⟨r, c, hc, -⟩ := hpar
  exact ⟨r, c, hc⟩

end Langlands.Global.Harris
