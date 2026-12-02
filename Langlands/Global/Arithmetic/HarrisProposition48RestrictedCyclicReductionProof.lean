import Langlands.Global.Arithmetic.HarrisProposition48RestrictedCyclicReductionStatement
import Langlands.Global.Arithmetic.HarrisProposition48ExactStabilizerRestrictedMultiplicityReductionProof

/-!
# Proofs of the reductions of Proposition 4.8 with the restricted cyclic inputs

The one-place induction on the normal-closure degree `[L : E]` of
`HarrisProposition48ExactStabilizerRestrictedMultiplicityReductionProof`, with the branch
hypothesis also receiving the induction hypothesis (solutions with complex-place parameters
of all valid spaced problems of smaller induction degree), which the restricted
distinctness statement needs. The module proves
`Proposition48RestrictedCyclicReductionStatement`,
`Proposition48RestrictedCyclicSupercuspidalDescentReductionStatement` and
`Proposition48AuxiliaryRestrictedCyclicReductionStatement`.
-/

noncomputable section

universe uF uV

set_option autoImplicit false

namespace Langlands.Global.Harris

open Langlands.Automorphic Langlands.Automorphic.Unramified Langlands.GaloisRepresentation
open LocalFactor.CommonClosure

namespace Proposition48Problem

/-- The one-place induction on the normal-closure degree `[L : E]` for problems under
condition (4.12) with both spacing clauses, as
`hasParameterSolution_of_isAuxiliaryExactStabilizerValid_of_isSpaced`, except that the
branch hypothesis `hBranch` also receives the induction hypothesis at the problem it
treats. -/
theorem hasParameterSolution_of_isAuxiliaryExactStabilizerValid_of_isSpaced_of_inductiveBranch
    (hRank : Proposition48ExactStabilizerAuxiliaryRankOneStatement.{uF, uV})
    (hNorm : Proposition48AuxiliaryParityNormalizationStatement.{uF})
    (hUntwist : Proposition48AuxiliaryParityUntwistStatement.{uF, uV})
    (hParam : Proposition48ExactStabilizerParameterUntwistStatement.{uF, uV})
    (hMackey : Proposition48MackeyStepStatement.{uF})
    (hMackeyInh : Proposition48ExactStabilizerMackeyInheritanceStatement.{uF})
    (hParityInh : Proposition48ExactStabilizerParityInheritanceStatement.{uF})
    (hBranch : ∀ (Q : Proposition48Problem.{uF}) (D : IntermediateField Q.E Q.L),
      Q.IsAuxiliaryExactStabilizerValid → Q.IsSpaced → Q.IsPrimeCyclicStep D →
      (Nat.card (Q.MackeyIndex D) = 1 ∨
        Nat.card (Q.MackeyIndex D) = Module.finrank Q.E D) →
      (∀ R : Proposition48Problem.{uF}, R.inductionDegree < Q.inductionDegree →
        R.IsAuxiliaryExactStabilizerValid → R.IsSpaced → R.HasParameterSolution.{uF, uV}) →
      (∀ a : Q.L ≃ₐ[Q.E] Q.L,
        ∃ (R : Proposition48Problem.{uF}) (ν : HeckeCharacter R.E)
          (χs : FieldCharacter R.F R.F') (r : ℕ)
          (S T : CuspidalOperatorRealization R.E r),
          Q.IsAuxiliaryMackeyChild D a R ∧
          R.IsAuxiliaryExactStabilizerValidAtParity (Module.finrank Q.E Q.E' - 1) ∧
          Module.finrank R.E R.E' = Q.mackeyRank D a ∧
          R.inductionDegree < Q.inductionDegree ∧
          R.IsAuxiliaryParityNormalization (Module.finrank Q.E Q.E' - 1) ν χs ∧
          R.IsUntwistedSolution.{uF, uV} ν S T ∧
          R.HasInducedComplexPlaceParameters S.isoClass) →
      Q.HasParameterSolution.{uF, uV})
    (Q : Proposition48Problem.{uF}) (hQ : Q.IsAuxiliaryExactStabilizerValid)
    (hQs : Q.IsSpaced) : Q.HasParameterSolution.{uF, uV} := by
  suffices h : ∀ (n : ℕ) (Q : Proposition48Problem.{uF}), Q.inductionDegree = n →
      Q.IsAuxiliaryExactStabilizerValid → Q.IsSpaced → Q.HasParameterSolution.{uF, uV} from
    h _ Q rfl hQ hQs
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Q hn hQ hQs
    subst hn
    have ih' : ∀ R : Proposition48Problem.{uF}, R.inductionDegree < Q.inductionDegree →
        R.IsAuxiliaryExactStabilizerValid → R.IsSpaced → R.HasParameterSolution.{uF, uV} :=
      fun R hR hRv hRs ↦ ih _ hR R rfl hRv hRs
    have hpos : 0 < Module.finrank Q.E Q.E' := Module.finrank_pos
    rcases Nat.lt_or_ge 1 (Module.finrank Q.E Q.E') with hgt | hle
    · obtain ⟨D, hD, hcard, hchildren⟩ := hMackey Q hQ.isAuxiliaryValid hgt
      refine hBranch Q D hQ hQs hD hcard ih' fun a ↦ ?_
      obtain ⟨R, hchild, hvalid, hrank, hdeg⟩ := hchildren a
      obtain ⟨ν, χs, r, S, T, hR⟩ :=
        exists_parameterUntwistedSolution_of_spacedChild hNorm hUntwist hParam hMackeyInh
          hParityInh Q D a hQ hQs ih' R hchild hvalid hrank hdeg
      exact ⟨R, ν, χs, r, S, T, hR⟩
    · exact hRank Q hQ.isAuxiliaryValid (by omega)

end Proposition48Problem

/-- The exact target `Proposition48RestrictedCyclicReductionStatement`: the twenty inputs,
with the restricted distinctness statement, prime branch and singleton branch and the
restricted forms of B2, B1 and B6, imply
`Proposition48ExactStabilizerSpacedStatement.{uF, 0, 0, 0, uV}`. -/
theorem proposition48RestrictedCyclicReduction :
    Proposition48RestrictedCyclicReductionStatement.{uF, uV} := by
  intro h
  obtain ⟨hRank, hNorm, hUntwist, hParam, hMackey, hMackeyInh, hParityInh, hDist, hPrime,
    hSingleton, hThm12, hRigid, hInv, hInd, hDesc, hWeak, hB5r, hB6r, hB7r, hBridge⟩ := h
  refine proposition48ExactStabilizerSpaced_of_hasParameterSolution fun Q hQ hQs ↦
    Proposition48Problem.hasParameterSolution_of_isAuxiliaryExactStabilizerValid_of_isSpaced_of_inductiveBranch
      hRank hNorm hUntwist hParam hMackey hMackeyInh hParityInh ?_ Q hQ hQs
  intro Q D hQ hQs hD hcard ih' hchildren
  rcases hcard with h1 | hp
  · exact hSingleton hThm12 hRigid hInv hDesc hB5r hB7r hBridge Q D hQ hQs hD h1 hchildren
  · exact hPrime hThm12 hRigid hInv hInd hWeak hB7r hBridge Q D hQ hQs hD hp
      (hDist hB6r Q D hQ hQs ih') hchildren

/-- The exact target `Proposition48RestrictedCyclicSupercuspidalDescentReductionStatement`:
the twenty inputs, with the supercuspidal descent B5 and the singleton branch
`Proposition48RestrictedCyclicSupercuspidalDescentSingletonBranchStatement`, imply
`Proposition48ExactStabilizerSpacedStatement.{uF, 0, 0, 0, uV}`. -/
theorem proposition48RestrictedCyclicSupercuspidalDescentReduction :
    Proposition48RestrictedCyclicSupercuspidalDescentReductionStatement.{uF, uV} := by
  intro h
  obtain ⟨hRank, hNorm, hUntwist, hParam, hMackey, hMackeyInh, hParityInh, hDist, hPrime,
    hSingleton, hThm12, hRigid, hInv, hInd, hDesc, hWeak, hB5, hB6r, hB7r, hBridge⟩ := h
  refine proposition48ExactStabilizerSpaced_of_hasParameterSolution fun Q hQ hQs ↦
    Proposition48Problem.hasParameterSolution_of_isAuxiliaryExactStabilizerValid_of_isSpaced_of_inductiveBranch
      hRank hNorm hUntwist hParam hMackey hMackeyInh hParityInh ?_ Q hQ hQs
  intro Q D hQ hQs hD hcard ih' hchildren
  rcases hcard with h1 | hp
  · exact hSingleton hThm12 hRigid hInv hDesc hB5 hB7r hBridge Q D hQ hQs hD h1 hchildren
  · exact hPrime hThm12 hRigid hInv hInd hWeak hB7r hBridge Q D hQ hQs hD hp
      (hDist hB6r Q D hQ hQs ih') hchildren

/-- The exact target `Proposition48AuxiliaryRestrictedCyclicReductionStatement`: the twenty
inputs of `Proposition48RestrictedCyclicReductionStatement` imply
`Proposition48AuxiliaryExactStabilizerSpacedStatement.{uF, uV}`; a solution with
complex-place parameters is in particular a solution. -/
theorem proposition48AuxiliaryRestrictedCyclicReduction :
    Proposition48AuxiliaryRestrictedCyclicReductionStatement.{uF, uV} := by
  intro h
  obtain ⟨hRank, hNorm, hUntwist, hParam, hMackey, hMackeyInh, hParityInh, hDist, hPrime,
    hSingleton, hThm12, hRigid, hInv, hInd, hDesc, hWeak, hB5r, hB6r, hB7r, hBridge⟩ := h
  intro Q hQ hQs
  obtain ⟨r, c, hc, -⟩ :=
    Proposition48Problem.hasParameterSolution_of_isAuxiliaryExactStabilizerValid_of_isSpaced_of_inductiveBranch
      hRank hNorm hUntwist hParam hMackey hMackeyInh hParityInh
      (fun Q D hQ hQs hD hcard ih' hchildren ↦ by
        rcases hcard with h1 | hp
        · exact hSingleton hThm12 hRigid hInv hDesc hB5r hB7r hBridge Q D hQ hQs hD h1 hchildren
        · exact hPrime hThm12 hRigid hInv hInd hWeak hB7r hBridge Q D hQ hQs hD hp
            (hDist hB6r Q D hQ hQs ih') hchildren)
      Q hQ hQs
  exact ⟨r, c, hc⟩

end Langlands.Global.Harris
