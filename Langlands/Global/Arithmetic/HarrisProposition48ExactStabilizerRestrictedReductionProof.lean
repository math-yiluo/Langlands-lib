import Langlands.Global.Arithmetic.HarrisProposition48ReductionProof
import Langlands.Global.Arithmetic.HarrisProposition48ExactStabilizerRestrictedDescentStatement

/-!
# The restricted reduction of Harris's Proposition 4.8 under condition (4.12)

The one-place induction on the normal-closure degree keeps the exact stabilizer
of each child and transports its complex-place parameters through parity
untwisting. The restricted reductions supply the two branches of the induction
from their named inputs, including the original form of Harris's Theorem 1.2.
-/

universe uF uV

set_option autoImplicit false

namespace Langlands.Global.Harris

open Langlands.Automorphic LocalFactor.CommonClosure

private theorem exactStabilizer_of_branches
    (hRank : Proposition48ExactStabilizerAuxiliaryRankOneStatement.{uF, uV})
    (hNorm : Proposition48AuxiliaryParityNormalizationStatement.{uF})
    (hUntwist : Proposition48AuxiliaryParityUntwistStatement.{uF, uV})
    (hParam : Proposition48ExactStabilizerParameterUntwistStatement.{uF, uV})
    (hMackey : Proposition48MackeyStepStatement.{uF})
    (hMackeyInh : Proposition48ExactStabilizerMackeyInheritanceStatement.{uF})
    (hParityInh : Proposition48ExactStabilizerParityInheritanceStatement.{uF})
    (hBranch : ∀ (Q : Proposition48Problem.{uF}) (D : IntermediateField Q.E Q.L),
      Q.IsAuxiliaryExactStabilizerValid → Q.IsPrimeCyclicStep D →
      (Nat.card (Q.MackeyIndex D) = 1 ∨
        Nat.card (Q.MackeyIndex D) = Module.finrank Q.E D) →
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
      Q.HasParameterSolution.{uF, uV}) :
    Proposition48ExactStabilizerStatement.{uF, 0, 0, 0, uV} := by
  have solve : ∀ (n : ℕ) (Q : Proposition48Problem.{uF}), Q.inductionDegree = n →
      Q.IsAuxiliaryExactStabilizerValid → Q.HasParameterSolution.{uF, uV} := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro Q hDegree hQ
      subst n
      rcases Nat.lt_or_ge 1 (Module.finrank Q.E Q.E') with hgt | hle
      · obtain ⟨D, hD, hCard, hChildren⟩ := hMackey Q hQ.isAuxiliaryValid hgt
        refine hBranch Q D hQ hD hCard fun a ↦ ?_
        obtain ⟨R, hChild, hValid, hChildRank, hChildDegree⟩ := hChildren a
        have hExact := hMackeyInh Q R _ _ D a hQ hChild hValid
        obtain ⟨ν, χs, hNormChild⟩ := hNorm R _ hValid
        let corrected := R.withCharacters (R.correctedCharacter ν) χs χs
        have hCorrected : corrected.IsAuxiliaryExactStabilizerValid :=
          hParityInh R _ ν χs hExact hNormChild
        have hCorrectedDegree : corrected.inductionDegree < Q.inductionDegree := by
          simpa only [corrected, Proposition48Problem.inductionDegree_withCharacters]
            using hChildDegree
        obtain ⟨r, c, hc, hParameters⟩ := ih _ hCorrectedDegree corrected rfl hCorrected
        obtain ⟨S, T, hClass, hST⟩ := hUntwist R _ ν χs hValid hNormChild r c hc
        subst c
        exact ⟨R, ν, χs, r, S, T, hChild, hExact, hChildRank, hChildDegree, hNormChild, hST,
          hParam R _ ν χs hValid hNormChild r S T hST hParameters⟩
      · have hpos : 0 < Module.finrank Q.E Q.E' := Module.finrank_pos
        exact hRank Q hQ.isAuxiliaryValid (by omega)
  intro p _ F F' E E' L _ _ _ _ _ _ _ _ _ _ _ _ e χ χs K₀ P Ps ξ he hDatum
  obtain ⟨hK, hST, hNC, -, -, -, -, hpPs, hPsc, hUPs, hUcPs, -, -, hExact, hAlg, hReg,
    hConjInv, -, hPsComp⟩ := hDatum
  let Q : Proposition48Problem.{uF} :=
    { p := p, F := F, F' := F', E := E, E' := E', L := L
      e := e, χ := χ, χs := χs, K₀ := K₀, P := P, Ps := Ps, ξ := ξ }
  have hQ : Q.IsAuxiliaryExactStabilizerValid :=
    ⟨he, hK, hST, hNC, hpPs, hPsc, hUPs, hUcPs, hExact, hAlg, hReg, hConjInv, hPsComp⟩
  obtain ⟨r, c, hc, -⟩ := solve _ Q rfl hQ
  exact ⟨r, c, hc⟩

/-- The general restricted reduction with the original Theorem 1.2 input. -/
theorem proposition48ExactStabilizerRestrictedReduction :
    Proposition48ExactStabilizerRestrictedReductionStatement.{uF, uV} := by
  intro h
  obtain ⟨hRank, hNorm, hUntwist, hParam, hMackey, hMackeyInh, hParityInh, hDist, hPrime,
    hSingleton, hThm12, hRigid, hInv, hInd, hLift, hDesc, hWeak, hB5r, hB6, hIsob, hB7r,
    hBridge⟩ := h
  refine exactStabilizer_of_branches hRank hNorm hUntwist hParam hMackey hMackeyInh hParityInh ?_
  intro Q D hQ hD hCard hChildren
  rcases hCard with hOne | hPrimeCard
  · exact hSingleton hThm12 hRigid hInv hDesc hB5r hB7r hBridge Q D hQ hD hOne hChildren
  · exact hPrime hThm12 hRigid hInv hInd hLift hWeak hB7r hBridge Q D hQ hD hPrimeCard
      (hDist hB6 hIsob hRigid Q D hQ hD hPrimeCard) hChildren

/-- The restricted reduction with the totally complex forms of the transfer inputs. -/
theorem proposition48ExactStabilizerRestrictedReductionTC :
    Proposition48ExactStabilizerRestrictedReductionTCStatement.{uF, uV} := by
  intro h
  obtain ⟨hRank, hNorm, hUntwist, hParam, hMackey, hMackeyInh, hParityInh, hDist, hPrime,
    hSingleton, hThm12, hRigid, hInv, hInd, hLift, hDesc, hWeak, hB5r, hB6, hIsob, hB7r,
    hBridge⟩ := h
  refine exactStabilizer_of_branches hRank hNorm hUntwist hParam hMackey hMackeyInh hParityInh ?_
  intro Q D hQ hD hCard hChildren
  rcases hCard with hOne | hPrimeCard
  · exact hSingleton hThm12 hRigid hInv hDesc hB5r hB7r hBridge Q D hQ hD hOne hChildren
  · exact hPrime hThm12 hRigid hInv hInd hLift hWeak hB7r hBridge Q D hQ hD hPrimeCard
      (hDist hB6 hIsob hRigid Q D hQ hD hPrimeCard) hChildren

end Langlands.Global.Harris
