import Langlands.Global.Arithmetic.HarrisProposition48ExactStabilizerRestrictedMultiplicityReductionProof

/-!
# Proof of the totally complex restricted reduction of Harris's Proposition 4.8 with multiplicity

The same one-place induction as
`proposition48ExactStabilizerRestrictedMultiplicityReduction`, with the branch
hypothesis supplied by the totally complex branches with multiplicity, the totally
complex distinctness statement and their totally complex foundational inputs.
-/

noncomputable section

universe uF uV

set_option autoImplicit false

namespace Langlands.Global.Harris

/-- The exact target
`Proposition48ExactStabilizerRestrictedMultiplicityReductionTCStatement`: the
twenty-two explicit inputs, with inputs 8, 9, 10, 12, 13 and 14–20 in their totally
complex forms, imply `Proposition48ExactStabilizerSpacedStatement.{uF, 0, 0, 0, uV}`. -/
theorem proposition48ExactStabilizerRestrictedMultiplicityReductionTC :
    Proposition48ExactStabilizerRestrictedMultiplicityReductionTCStatement.{uF, uV} := by
  intro h
  obtain ⟨hRank, hNorm, hUntwist, hParam, hMackey, hMackeyInh, hParityInh, hDist, hPrime,
    hSingleton, hThm12, hRigid, hInv, hInd, hLift, hDesc, hWeak, hB5r, hB6, hIsob, hB7r,
    hBridge⟩ := h
  refine proposition48ExactStabilizerSpaced_of_hasParameterSolution fun Q hQ hQs ↦
    Proposition48Problem.hasParameterSolution_of_isAuxiliaryExactStabilizerValid_of_isSpaced
      hRank hNorm hUntwist hParam hMackey hMackeyInh hParityInh ?_ Q hQ hQs
  intro Q D hQ hQs hD hcard hchildren
  rcases hcard with h1 | hp
  · exact hSingleton hThm12 hRigid hInv hDesc hB5r hB7r hBridge Q D hQ hQs hD h1 hchildren
  · exact hPrime hThm12 hRigid hInv hInd hLift hWeak hB7r hBridge Q D hQ hQs hD hp
      (hDist hB6 hIsob hRigid Q D hQ hD hp) hchildren

end Langlands.Global.Harris
