import Langlands.Global.Arithmetic.HarrisProposition48ReductionProof
import Langlands.Global.Arithmetic.HarrisProposition48MultiplicityStatement
import Langlands.Global.Arithmetic.HarrisProposition48SpacedInheritance

/-!
# Proof of the restricted reduction of Harris's Proposition 4.8 with multiplicity

The one-place induction on the normal-closure degree `[L : E]` of a
`Proposition48Problem` under condition (4.12) (`IsAuxiliaryExactStabilizerValid`)
and the two clauses of `IsSpaced` (even real degree, weights at distance at least
two), with solutions that carry the complex-place parameters of the induced
representation (`HasParameterSolution`). The rank-one, parity, parameter, Mackey-step
and inheritance inputs are hypotheses, and the branch is abstracted so that the same
induction also serves the totally complex form. The module then recovers
`Proposition48ExactStabilizerSpacedStatement` from a datum and proves
`Proposition48ExactStabilizerRestrictedMultiplicityReductionStatement`.
-/

noncomputable section

universe uF uV

set_option autoImplicit false

namespace Langlands.Global.Harris

open Langlands.Automorphic Langlands.Automorphic.Unramified Langlands.GaloisRepresentation
open LocalFactor.CommonClosure

namespace Proposition48Problem

/-- One child of the Mackey step, at the inherited parity and of smaller degree,
yields the child data required by both exact-stabilizer branches with multiplicity:
upgrade the child to condition (4.12), normalize its parity, solve the corrected child
(which keeps (4.12), both spacing clauses and the fields) by the induction hypothesis,
untwist on actual realizations and transport the complex-place parameters. -/
theorem exists_parameterUntwistedSolution_of_spacedChild
    (hNorm : Proposition48AuxiliaryParityNormalizationStatement.{uF})
    (hUntwist : Proposition48AuxiliaryParityUntwistStatement.{uF, uV})
    (hParam : Proposition48ExactStabilizerParameterUntwistStatement.{uF, uV})
    (hMackeyInh : Proposition48ExactStabilizerMackeyInheritanceStatement.{uF})
    (hParityInh : Proposition48ExactStabilizerParityInheritanceStatement.{uF})
    (Q : Proposition48Problem.{uF}) (D : IntermediateField Q.E Q.L) (a : Q.L ≃ₐ[Q.E] Q.L)
    (hQ : Q.IsAuxiliaryExactStabilizerValid) (hQs : Q.IsSpaced)
    (ih : ∀ R : Proposition48Problem.{uF}, R.inductionDegree < Q.inductionDegree →
      R.IsAuxiliaryExactStabilizerValid → R.IsSpaced → R.HasParameterSolution.{uF, uV})
    (R : Proposition48Problem.{uF}) (hchild : Q.IsAuxiliaryMackeyChild D a R)
    (hvalid : R.IsAuxiliaryValidAtParity (Module.finrank Q.E Q.E' - 1))
    (hrank : Module.finrank R.E R.E' = Q.mackeyRank D a)
    (hdeg : R.inductionDegree < Q.inductionDegree) :
    ∃ (ν : HeckeCharacter R.E) (χs : FieldCharacter R.F R.F') (r : ℕ)
      (S T : CuspidalOperatorRealization R.E r),
      Q.IsAuxiliaryMackeyChild D a R ∧
      R.IsAuxiliaryExactStabilizerValidAtParity (Module.finrank Q.E Q.E' - 1) ∧
      Module.finrank R.E R.E' = Q.mackeyRank D a ∧
      R.inductionDegree < Q.inductionDegree ∧
      R.IsAuxiliaryParityNormalization (Module.finrank Q.E Q.E' - 1) ν χs ∧
      R.IsUntwistedSolution.{uF, uV} ν S T ∧
      R.HasInducedComplexPlaceParameters S.isoClass := by
  have hvalidX : R.IsAuxiliaryExactStabilizerValidAtParity (Module.finrank Q.E Q.E' - 1) :=
    hMackeyInh Q R _ _ D a hQ hchild hvalid
  have hRs : R.IsSpaced := IsSpaced.of_auxiliaryMackeyChild Q D a hQs hchild
  obtain ⟨ν, χs, hν⟩ := hNorm R _ hvalid
  have hcorr : (R.withCharacters (R.correctedCharacter ν) χs χs).IsAuxiliaryExactStabilizerValid :=
    hParityInh R _ ν χs hvalidX hν
  have hcorrs : (R.withCharacters (R.correctedCharacter ν) χs χs).IsSpaced :=
    hRs.withCorrectedCharacter ν χs χs
  have hdeg' : (R.withCharacters (R.correctedCharacter ν) χs χs).inductionDegree <
      Q.inductionDegree := by
    rwa [inductionDegree_withCharacters]
  obtain ⟨r, c, hc, hpar⟩ := ih _ hdeg' hcorr hcorrs
  obtain ⟨S, T, hT, hST⟩ := hUntwist R _ ν χs hvalid hν r c hc
  subst hT
  exact ⟨ν, χs, r, S, T, hchild, hvalidX, hrank, hdeg, hν, hST,
    hParam R _ ν χs hvalid hν r S T hST hpar⟩

/-- The one-place induction on the normal-closure degree `[L : E]` for problems under
condition (4.12) with both spacing clauses. The branch hypothesis `hBranch` stands for
the prime and singleton branches (with distinctness and their foundational inputs
already applied); rank one uses the rank-one input with complex-place parameters. -/
theorem hasParameterSolution_of_isAuxiliaryExactStabilizerValid_of_isSpaced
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
      refine hBranch Q D hQ hQs hD hcard fun a ↦ ?_
      obtain ⟨R, hchild, hvalid, hrank, hdeg⟩ := hchildren a
      obtain ⟨ν, χs, r, S, T, hR⟩ :=
        exists_parameterUntwistedSolution_of_spacedChild hNorm hUntwist hParam hMackeyInh
          hParityInh Q D a hQ hQs ih' R hchild hvalid hrank hdeg
      exact ⟨R, ν, χs, r, S, T, hR⟩
    · exact hRank Q hQ.isAuxiliaryValid (by omega)

end Proposition48Problem

/-- A datum of `Proposition48ExactStabilizerSpacedStatement` over small fields is a
`Proposition48Problem` with one-place validity under condition (4.12) and both spacing
clauses, and the first component of its `HasParameterSolution` is the original
four-part conclusion. -/
theorem proposition48ExactStabilizerSpaced_of_hasParameterSolution
    (h : ∀ Q : Proposition48Problem.{uF}, Q.IsAuxiliaryExactStabilizerValid → Q.IsSpaced →
      Q.HasParameterSolution.{uF, uV}) :
    Proposition48ExactStabilizerSpacedStatement.{uF, 0, 0, 0, uV} := by
  intro p _ F F' E E' L _ _ _ _ _ _ _ _ _ _ _ _ e χ χs K₀ P Ps ξ hnr hdatum
  obtain ⟨⟨hK, hST, hNC, -, -, -, -, hpPs, hPsc, hUPs, hUcPs, -, -, hex, halg, hreg, hci, -,
    hPscomp⟩, heven, hspaced⟩ := hdatum
  obtain ⟨r, c, hc, -⟩ := h
    { p := p, F := F, F' := F', E := E, E' := E', L := L
      e := e, χ := χ, χs := χs, K₀ := K₀, P := P, Ps := Ps, ξ := ξ }
    ⟨hnr, hK, hST, hNC, hpPs, hPsc, hUPs, hUcPs, hex, halg, hreg, hci, hPscomp⟩
    ⟨heven, hspaced⟩
  exact ⟨r, c, hc⟩

/-- The exact target `Proposition48ExactStabilizerRestrictedMultiplicityReductionStatement`:
the twenty-two explicit inputs, with Harris's Theorem 1.2 with multiplicity, the
branches with multiplicity and the restricted supercuspidal descent B5r, imply
`Proposition48ExactStabilizerSpacedStatement.{uF, 0, 0, 0, uV}`. -/
theorem proposition48ExactStabilizerRestrictedMultiplicityReduction :
    Proposition48ExactStabilizerRestrictedMultiplicityReductionStatement.{uF, uV} := by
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
