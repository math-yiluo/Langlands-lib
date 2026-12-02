import Langlands.Global.Arithmetic.HarrisProposition48ExactStabilizerMultiplicitySingletonReductionStatement
import Langlands.Global.Arithmetic.HarrisProposition48SingletonChildProof
import Langlands.Global.Arithmetic.HarrisProposition48MackeyChildTransportProof
import Langlands.Automorphic.ArithmeticComapConjugateSelfDualProof
import Langlands.Automorphic.ArithmeticComapSupercuspidalComponentProof
import Langlands.Global.Arithmetic.HarrisProposition48SingletonGaloisProof
import Langlands.Global.Arithmetic.HarrisConjugateSelfDualUnitaryCentralCharacterProof
import Langlands.Global.Arithmetic.HarrisWeakBaseChangeUnitaryCentralCharacterProof
import Langlands.Global.Arithmetic.HarrisSplitPlaceNeConjPlaceProof
import Langlands.Global.Arithmetic.HarrisProposition48AuxiliaryStepPlacesProof
import Langlands.Global.Arithmetic.HarrisConjugateSelfDualSupercuspidalConjPlaceProof
import Langlands.Automorphic.CuspidalAllLocalIrreduciblePresentationProof
import Langlands.Automorphic.CuspidalPresentationUniverse
import Langlands.Automorphic.AssociatedPresentationComparison
import Langlands.Automorphic.Unramified.CyclicWeakBaseChangeComplexPlaceComparisons
import Langlands.Automorphic.Unramified.ComplexPlaceParameterTransportInvolution
import Langlands.Global.Arithmetic.HarrisProposition48SingletonInducedParameterProof
import Langlands.Global.Arithmetic.HarrisWeakInductionConjugateSelfDualTCProof
import Langlands.Automorphic.RegularHighestWeight
import Langlands.Global.Arithmetic.HarrisProposition48MackeyCMProof

/-!
# Proof of the totally complex reduction of the restricted exact-stabilizer singleton branch

Proves `Proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchReductionTCStatement`:
regular highest weight from the induced complex-place parameters and the descent step with
Theorem 1.2 with multiplicity imply the totally complex restricted exact-stabilizer singleton
branch of the induction for Harris (1998), Proposition 4.8, under condition (4.12). The child
of the trivial double coset is transported to the step field `D`; every cyclic descent of the
transported constituent to `E` is shown to be supercuspidal at the auxiliary place and at its
conjugate (B5r, twice), to have the complex-place parameters of the representation induced
from `ξ` (restricted B7(1)) and hence regular highest weight; the descent step then selects
a descent that weakly induces `ξ`.
-/

noncomputable section

universe uF uV

set_option autoImplicit false

namespace Langlands.Global.Harris

open NumberField Langlands.Automorphic Langlands.Automorphic.Unramified
open AdelicFunctoriality Langlands.LocalFactor.Archimedean
open CuspidalOperatorRealization (IsoClass)

/-- When `L` is the normal closure of `E'/E` and some intermediate field of `L/E` has
prime degree over `E`, the degree `[E' : E]` is not `1`: otherwise every embedding of `E'`
into `L` has image `E`, so the normal closure, their compositum, is `E` itself. -/
private theorem finrank_ne_one_of_prime_intermediateField (Q : Proposition48Problem.{uF})
    (D : IntermediateField Q.E Q.L) (hnormal : IsNormalClosure Q.E Q.E' Q.L)
    (hprime : (Module.finrank Q.E D).Prime) : Module.finrank Q.E Q.E' ≠ 1 := by
  intro h1
  have hbot : ∀ φ : Q.E' →ₐ[Q.E] Q.L, φ.fieldRange = ⊥ := fun φ => by
    rw [← IntermediateField.finrank_eq_one_iff, ← h1]
    exact φ.equivFieldRange.toLinearEquiv.finrank_eq.symm
  have htop : IntermediateField.normalClosure Q.E Q.E' Q.L = ⊤ :=
    (Algebra.IsAlgebraic.isNormalClosure_iff.mp hnormal).2
  rw [normalClosure_def] at htop
  have hD : D = ⊥ := by
    apply le_bot_iff.mp
    calc D ≤ ⊤ := le_top
      _ = ⨆ φ : Q.E' →ₐ[Q.E] Q.L, φ.fieldRange := htop.symm
      _ ≤ ⊥ := iSup_le fun φ => (hbot φ).le
  rw [hD, IntermediateField.finrank_bot] at hprime
  exact Nat.not_prime_one hprime

/-- The exact target
`Proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchReductionTCStatement`.
The child of the trivial double coset is transported to `D`. Every cyclic descent of the
transported constituent is supercuspidal at the auxiliary place and at its conjugate (B5r,
with the two places in either order), has the induced complex-place parameters
(restricted B7(1)) and so regular highest weight (interface 1); the descent step
(interface 2) selects a descent that weakly induces `Q.ξ`. The bridge premise and the
child's exact-stabilizer validity are not used. -/
theorem proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchReductionTC :
    Proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchReductionTCStatement.{uF, uV} := by
  intro hRHW hSel hThm12 hRig hInv hDesc hB5r hB7 _ Q D hQes hsp hstep hcard hchild
  let : CompactSpace (AdeleQuotient D) := compactSpace_adeleQuotient D
  -- Step 0: the data.
  have hQ : Q.IsAuxiliaryValid := hQes.isAuxiliaryValid
  obtain ⟨_, hsplit, _, hnormal, hpv, _, _, _, _, halg, _, hinv, _⟩ := id hQ
  obtain ⟨hgal, hcyc, hprime⟩ := id hstep
  let : IsGalois Q.E D := hgal
  let : IsCyclic (D ≃ₐ[Q.E] D) := hcyc
  let : IsNormalClosure Q.E Q.E' Q.L := hnormal
  let : Normal Q.E Q.L := IsNormalClosure.normal (K := Q.E')
  let : IsGalois Q.E Q.L := ⟨⟩
  let : IsCMField Q.L := CMRealization.isCMField_of_normalClosure Q.E Q.E' Q.L
  let : IsCMField D := CMRealization.isCMField_intermediateField D
  -- Step 1: the child of the trivial double coset and its normalization.
  obtain ⟨R, ν, χs, r, S, T, hR, -, hRrank, -, hRnorm, hsol, hSpar⟩ := hchild 1
  obtain ⟨hdeg, -, -, hSind, -, hScsd, hSsc⟩ :=
    proposition48SingletonChildNormalization.{uF, uV} Q D hQ hstep hcard R ν χs r S T hR
      hRrank hRnorm hsol
  -- Step 2: transport of `S` to the step field `D`.
  obtain ⟨e, e', j, -, he, -, -, hξ, -, hPs⟩ :
      ∃ (e : R.E ≃+* D) (e' : R.E' ≃+* Q.mackeyField D 1) (j : R.L →+* Q.L),
        R.p = Q.p ∧
        (∀ x : R.E, (e' (algebraMap R.E R.E' x) : Q.L) = (e x : Q.L)) ∧
        (∀ x : R.E', j (algebraMap R.E' R.L x) = (e' x : Q.L)) ∧
        Set.range (fun x : R.K₀ ↦ ((e (x : R.E) : D) : Q.L)) =
          Set.range (fun x : Q.K₀ ↦ algebraMap Q.E Q.L (x : Q.E)) ∧
        R.ξ = (Q.mackeyCharacter D 1).comp
          (ContinuousMonoidHom.toContinuousMonoidHom (ideleClassEquiv e')) ∧
        (finitePlaceEquiv e.symm R.Ps.v).asIdeal.LiesOver Q.Ps.v.asIdeal ∧
        (finitePlaceEquiv e.symm R.Ps.v).asIdeal.LiesOver Q.Ps.v.asIdeal := hR
  let T₀ : CuspidalOperatorRealization D r := S.arithmeticComap e.symm
  obtain ⟨h3a, h3b⟩ := proposition48MackeyChildTransport.{uF, uV} Q D 1 R e e' he hξ r S
  have hT₀mc : Q.IsMackeyConstituent.{uF, uV} D 1 T₀.isoClass := h3a hSind
  have hT₀par := h3b hSpar
  have hT₀csd : T₀.isoClass.IsConjugateSelfDual :=
    arithmeticComapConjugateSelfDual D R.E e.symm r S.isoClass hScsd
  have hT₀u := conjugateSelfDualUnitaryCentralCharacter D r T₀ hT₀csd
  -- Step 3: the auxiliary places of `D` and the supercuspidal components of `T₀` there.
  let w₀ : FinitePlacesAbove D Q.Ps.v := ⟨finitePlaceEquiv e.symm R.Ps.v, hPs⟩
  obtain ⟨wc, hwc, huniq, huniqc⟩ := proposition48AuxiliaryStepPlaces Q D hQ w₀
  have hT₀sc : T₀.isoClass.HasSupercuspidalComponent.{0, uV} w₀.1 :=
    arithmeticComapSupercuspidalComponent D R.E e.symm r S.isoClass R.Ps.v hSsc
  have hT₀scc : T₀.isoClass.HasSupercuspidalComponent.{0, uV} wc.1 := by
    rw [hwc]
    exact conjugateSelfDualSupercuspidalConjPlace D r T₀.isoClass w₀.1 hT₀csd hT₀sc
  have hne := splitPlaceNeConjPlace Q.p Q.E Q.K₀ Q.Ps.v hsplit hpv
  -- Step 4: one presentation of `T₀`, with local factors in `uV`, supercuspidal at both.
  obtain ⟨P₁, hP₁⟩ := (IsoClass.hasSupercuspidalComponent_iff T₀ _).mp hT₀sc
  obtain ⟨P₂, hP₂⟩ := (IsoClass.hasSupercuspidalComponent_iff T₀ _).mp hT₀scc
  obtain ⟨P₀, hP₀⟩ := cuspidalAllLocalIrreduciblePresentationExistence D r T₀ P₁
  obtain ⟨P, hP⟩ : ∃ P : CuspidalSpectralPresentation.{0, uV} T₀, ∀ v,
      (P.localComponent v).IsIrreducible ∧ (P.localComponent v).IsAdmissible :=
    P₀.exists_small hP₀
  have hPw : (P.localComponent w₀.1).IsSupercuspidal := by
    obtain ⟨hI, -, -⟩ := id hP₁
    exact LocalRealization.IsSupercuspidal.of_isoClass_eq
      (CuspidalSpectralPresentation.localComponent_isoClass_eq P₁ P w₀.1 hI (hP w₀.1).1) hP₁
  have hPwc : (P.localComponent wc.1).IsSupercuspidal := by
    obtain ⟨hI, -, -⟩ := id hP₂
    exact LocalRealization.IsSupercuspidal.of_isoClass_eq
      (CuspidalSpectralPresentation.localComponent_isoClass_eq P₂ P wc.1 hI (hP wc.1).1) hP₂
  -- Step 5: Galois stability of `T₀`.
  have hT₀stable : ∀ σ : D ≃ₐ[Q.E] D, T₀.isoClass.IsGaloisStable σ :=
    proposition48SingletonMackeyGaloisStableTC hRig hInv Q D hnormal hcard r T₀ hT₀mc
  -- Step 6: every cyclic descent of `T₀` is supercuspidal at `v₀` and its conjugate, has
  -- the induced complex-place parameters, and has regular highest weight.
  have hdesc : ∀ c : IsoClass Q.E r,
      IsoClass.IsWeakBaseChangeOf.{0, 0, uV, uV} T₀.isoClass c →
        (c.HasRegularHighestWeight ∧ c.HasSupercuspidalComponent.{0, uV} Q.Ps.v) ∧
          Q.HasInducedComplexPlaceParameters c := by
    intro c hbc
    obtain ⟨S₀, rfl⟩ := c.exists_representative
    have hS₀u := weakBaseChangeUnitaryCentralCharacter.{0, 0, uV, uV} Q.E D r S₀ T₀ hT₀u hbc
    have hS₀sc : S₀.isoClass.HasSupercuspidalComponent.{0, uV} Q.Ps.v :=
      hB5r Q.E D hprime Q.Ps.v w₀ huniq (conjPlace Q.E Q.Ps.v) wc hne.symm huniqc
        r S₀ T₀ P hS₀u hPw hPwc hbc
    have hS₀scc : S₀.isoClass.HasSupercuspidalComponent.{0, uV} (conjPlace Q.E Q.Ps.v) :=
      hB5r Q.E D hprime (conjPlace Q.E Q.Ps.v) wc huniqc Q.Ps.v w₀ hne huniq
        r S₀ T₀ P hS₀u hPwc hPw hbc
    have hpars : Q.HasInducedComplexPlaceParameters S₀.isoClass := by
      intro v
      obtain ⟨w⟩ := nonempty_infinitePlacesAbove (E := D) v.1
      obtain ⟨ds, hds, d, en, dχ, hdχ, hperm⟩ := hT₀par (complexPlaceAbove v w)
      refine ⟨complexPlaceParameterTransport v w ds, ?_,
        proposition48SingletonInducedParameter Q D hnormal hcard v w ds d en dχ hdχ hperm⟩
      refine ((hB7 Q.E D hprime Q.Ps.v hne w₀ wc huniq huniqc).1 r S₀ T₀ hS₀u hT₀u
        hS₀sc hS₀scc hT₀sc hT₀scc hbc v w _).mpr ?_
      rwa [complexPlaceParameterTransport_involutive v w ds]
    exact ⟨⟨hRHW Q halg hsp.2 hinv r S₀.isoClass hpars, hS₀sc⟩, hpars⟩
  -- Step 7: the descent step.
  have hr : 1 ≤ r := by
    have h1 := hSind.rank_eq
    have h2 := finrank_ne_one_of_prime_intermediateField Q D hnormal hprime
    have h3 : 0 < Module.finrank Q.E Q.E' := Module.finrank_pos
    omega
  obtain ⟨c, hbc, hcind⟩ := hSel hThm12 hRig hDesc Q D hQ hsp hstep hcard r T₀ hr hT₀u
    hT₀csd hT₀mc hT₀stable fun c hc => (hdesc c hc).1
  -- Step 8: the solution.
  obtain ⟨⟨hcreg, hcsc⟩, hcpar⟩ := hdesc c hbc
  exact ⟨r, c, ⟨hcind, hcreg.isRegularAlgebraic,
    weakInductionConjugateInverseSelfDualTC hRig Q.E Q.E' Q.ξ r c hinv hcind, hcsc⟩, hcpar⟩

end Langlands.Global.Harris
