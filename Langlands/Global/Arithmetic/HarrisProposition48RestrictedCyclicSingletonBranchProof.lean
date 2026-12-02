import Langlands.Global.Arithmetic.HarrisProposition48RestrictedCyclicSingletonBranchStatement
import Langlands.Global.Arithmetic.HarrisProposition48ExactStabilizerMultiplicitySingletonReductionProof
import Langlands.Global.Arithmetic.HarrisProposition48ExactStabilizerMultiplicityReductionProof
import Langlands.Global.Arithmetic.HarrisProposition48RegularHighestWeightProof
import Langlands.Global.Arithmetic.HenniartTwistingCharacterProof
import Langlands.Global.Arithmetic.HarrisProposition48DescentTwistProof
import Langlands.Global.Arithmetic.HarrisProposition48DescentRestrictionCharactersProof
import Langlands.Global.Arithmetic.HarrisProposition48DescentPairPoleReduction
import Langlands.Global.Arithmetic.HarrisProposition48DescentUntwistProof
import Langlands.Global.Factors.CuspidalSelfPairLogLimitProof
import Langlands.Global.Factors.CyclicBaseChangeTwistSumPairLogLimitProof
import Langlands.Global.Factors.WeakInductionPairLogLimitProof

/-!
# The singleton branch of Proposition 4.8 with restricted cyclic stable descent

The transported Mackey constituent is supercuspidal at the two conjugate auxiliary places
and Galois stable. Restricted cyclic stable descent therefore supplies a cuspidal descent.
The multiplicity argument selects a descent weakly induced from the given Hecke character.
The two-place descent and complex-place comparison then give the parameter solution.
-/

noncomputable section

universe uF uV

set_option autoImplicit false

namespace Langlands.Global.Harris

open NumberField Langlands.Automorphic Langlands.Automorphic.Unramified
open AdelicFunctoriality Langlands.LocalFactor.Archimedean Langlands.GaloisRepresentation
open InfinitePlace.Completion Langlands.LocalFactor.CommonClosure Langlands.Unramified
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

/-- Given one cuspidal descent of the stable constituent, the argument with multiplicity
selects a descent weakly induced from the original character. -/
private theorem exists_monomialDescent_of_hasDescent
    (hThm : Harris1998Theorem12CuspidalMultiplicityStatement.{0, uV, uV})
    (Q : Proposition48Problem.{uF}) (D : IntermediateField Q.E Q.L)
    (hvalid : Q.IsAuxiliaryValid) (hspaced : Q.IsSpaced)
    (hstep : Q.IsPrimeCyclicStep D) (hcard : Nat.card (Q.MackeyIndex D) = 1)
    [IsCMField D] [CompactSpace (AdeleQuotient D)]
    (r : ℕ) (S : CuspidalOperatorRealization D r) (hr : 1 ≤ r)
    (hunit : ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter S)
    (hcsd : S.isoClass.IsConjugateSelfDual) (hmack : Q.IsMackeyConstituent.{uF, uV} D 1 S.isoClass)
    (hstable : ∀ σ : D ≃ₐ[Q.E] D, S.isoClass.IsGaloisStable σ)
    (hprops : ∀ c : IsoClass Q.E r, IsoClass.IsWeakBaseChangeOf.{0, 0, uV, uV} S.isoClass c →
      c.HasRegularHighestWeight ∧ c.HasSupercuspidalComponent.{0, uV} Q.Ps.v)
    (c₀ : IsoClass Q.E r) (hc₀ : IsoClass.IsWeakBaseChangeOf.{0, 0, uV, uV} S.isoClass c₀) :
    ∃ c : IsoClass Q.E r, IsoClass.IsWeakBaseChangeOf.{0, 0, uV, uV} S.isoClass c ∧
      c.IsWeakAutomorphicInductionOf.{0, 0, uV} Q.ξ := by
  have : IsGalois Q.E D := hstep.1
  have : IsCyclic (D ≃ₐ[Q.E] D) := hstep.2.1
  obtain ⟨η, hη⟩ := (HeckeCharacter.cyclicNormKernelCharacter.{0, 0} Q.E D).1
  obtain ⟨S₀, rfl⟩ := c₀.exists_representative
  -- The finite-order twist to the hypotheses of Theorem 1.2.
  obtain ⟨φ, hφφ⟩ := henniartTwistingCharacter Q.E
  obtain ⟨ψ, T₀, hfin, hdet, hcsd₀, hreg₀, hsc₀⟩ :=
    proposition48DescentTheorem12Twist.{uF, uV} Q D hvalid hspaced hstep hcard r S hr hunit
      hcsd hmack hstable hprops φ hφφ S₀ hc₀
  -- Theorem 1.2 with multiplicity for the twist.
  have hK₀ := hvalid.2.1
  have : IsTotallyComplex Q.K₀ := hK₀.2.1
  have hsplit : Harris.IsSplitImaginaryQuadratic (residueCharacteristic Q.Ps.v) Q.K₀ := by
    rw [residueCharacteristic_eq_of_natCast_mem Q.prime.out hvalid.2.2.2.2.1]
    exact hK₀
  have hthm : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ιℓ : ℂ ≃+* PadicAlgCl ℓ),
      ∃ (a : ℕ) (R : Objects.{0, 0, uV} Q.E (PadicAlgCl ℓ)),
        0 < a ∧ R.val.rank = a * (r + 1) ∧
        Representation.IsSemisimpleRepresentation R.val.representation ∧
        T₀.isoClass.IsHenniartAssociatedAt.{0, 0, uV, uV} ιℓ.toRingHom R a := fun ℓ _ ιℓ =>
    hThm Q.E (realIntermediateField Q.E) Q.K₀ inferInstance hK₀.1 hK₀.2.1
      (realIntermediateField_sup_eq_top Q.K₀)
      hspaced.1.even_finrank_realIntermediateField r hr T₀.isoClass Q.Ps.v hreg₀ hcsd₀ hsc₀
      hsplit ℓ ιℓ
  -- Restriction to the `a` characters, and their equality by the pole of order `a²`.
  obtain ⟨a, i, s, t, ha, hi, hs, ht, hid⟩ :=
    proposition48DescentRestrictionCharacters.{uF, uV} Q D hvalid hspaced hstep hcard r S hr
      hunit hcsd hmack hstable η hη S₀ T₀ ψ hc₀ hfin hdet hcsd₀ hreg₀ hthm
  have hPair := proposition48DescentPairPoleReduction.{uF, uV}
    cuspidalSelfPairLogLimit cyclicBaseChangeTwistSumPairLogLimit
    WeakInductionPairLog.weakInductionTwistedPairLogLimit
  have hall := hPair Q D hvalid hspaced hstep hcard r S hr hunit hcsd hmack hstable η hη S₀ T₀ ψ
    hc₀ hdet hcsd₀ a i s t hi hs ht hid
  let k₀ : Fin a := ⟨0, ha⟩
  -- The `a`-th root: `T₀` is a weak automorphic induction of `ξ · ((ψ η^{i₀}) ∘ N)`.
  have hti : ∀ k, (t k).IsWeakInductionOf
      (Q.ξ * HeckeCharacter.normComp (L := Q.E') (ψ * η ^ i k₀)) := fun k => by
    rw [← hall k k₀]
    exact ht k
  have hsWI : s.IsWeakInductionOf (Q.ξ * HeckeCharacter.normComp (L := Q.E') (ψ * η ^ i k₀)) := by
    refine ⟨(hti k₀).1, ?_⟩
    filter_upwards [hid, Filter.eventually_all.mpr fun k => (hti k).2,
      Filter.eventually_all.mpr fun k => (t k).exceptional.eventually_cofinite_notMem]
      with v hv1 hv2 hv3
    intro hvs
    refine ⟨(hv2 k₀ (hv3 k₀)).1, fun ϖ hϖ => ?_⟩
    have hk : ∀ k, (t k).eulerPolynomial v (hv3 k) = (t k₀).eulerPolynomial v (hv3 k₀) := by
      intro k
      rw [(hv2 k (hv3 k)).2 ϖ hϖ, (hv2 k₀ (hv3 k₀)).2 ϖ hϖ]
    have hpow : s.eulerPolynomial v hvs ^ a = (t k₀).eulerPolynomial v (hv3 k₀) ^ a := by
      rw [hv1 hvs hv3, Finset.prod_congr rfl fun k _ => hk k, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    rw [eq_of_pow_eq_pow_of_eval_zero ha (s.eulerPolynomial_eval_zero v hvs)
      ((t k₀).eulerPolynomial_eval_zero v (hv3 k₀)) hpow]
    exact (hv2 k₀ (hv3 k₀)).2 ϖ hϖ
  -- Untwisting the selected descent.
  exact proposition48DescentUntwist.{uF, uV} Q D hvalid hspaced hstep hcard r S hr hunit
    hcsd hmack hstable η hη S₀ T₀ ψ (i k₀) hc₀ hdet ⟨s, hs, hsWI⟩

set_option maxHeartbeats 600000 in
/-- The singleton branch with restricted cyclic stable descent and restricted
supercuspidal descent. -/
theorem proposition48RestrictedCyclicSingletonBranch :
    Proposition48RestrictedCyclicSingletonBranchStatement.{uF, uV} := by
  intro hThm12 _ _ hB1r hB5r hB7 _ Q D hQes hsp hstep hcard hchild
  have hRig : CuspidalSpectralRigidityTCStatement.{0, uV} := cuspidalSpectralRigidityTC
  have hInv : Proposition48IsobaricInvarianceTCStatement.{uV} := proposition48IsobaricInvarianceTC
  have hB5rTC :=
    restrictedCyclicWeakBaseChangeSupercuspidalTC_of_restrictedCyclicWeakBaseChangeSupercuspidal hB5r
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
  obtain ⟨e, e', _j, -, he, -, -, hξ, -, hPs⟩ :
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
      hB5rTC Q.E D hprime Q.Ps.v w₀ huniq (conjPlace Q.E Q.Ps.v) wc hne.symm huniqc
        r S₀ T₀ P hS₀u hPw hPwc hbc
    have hS₀scc : S₀.isoClass.HasSupercuspidalComponent.{0, uV} (conjPlace Q.E Q.Ps.v) :=
      hB5rTC Q.E D hprime (conjPlace Q.E Q.Ps.v) wc huniqc Q.Ps.v w₀ hne huniq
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
    exact ⟨⟨proposition48InducedParameterRegularHighestWeight Q halg hsp.2 hinv r S₀.isoClass hpars, hS₀sc⟩, hpars⟩
  -- The prime step excludes rank one in the normal-closure datum.
  have hr : 1 ≤ r := by
    have h1 := hSind.rank_eq
    have h2 := finrank_ne_one_of_prime_intermediateField Q D hnormal hprime
    have h3 : 0 < Module.finrank Q.E Q.E' := Module.finrank_pos
    omega
  -- Existence comes from restricted cyclic descent at the conjugate auxiliary pair.
  obtain ⟨c₀, hc₀⟩ := hB1r Q.E D hprime Q.Ps.v hne w₀ wc huniq huniqc r T₀
    hT₀u hT₀sc hT₀scc hT₀stable
  obtain ⟨c, hbc, hcind⟩ := exists_monomialDescent_of_hasDescent hThm12 Q D hQ hsp hstep
    hcard r T₀ hr hT₀u hT₀csd hT₀mc hT₀stable (fun c hc => (hdesc c hc).1) c₀ hc₀
  -- Assemble the solution with the induced complex-place parameters.
  obtain ⟨⟨hcreg, hcsc⟩, hcpar⟩ := hdesc c hbc
  exact ⟨r, c, ⟨hcind, hcreg.isRegularAlgebraic,
    weakInductionConjugateInverseSelfDualTC hRig Q.E Q.E' Q.ξ r c hinv hcind, hcsc⟩, hcpar⟩

/-- The same branch with the unrestricted supercuspidal descent premise. -/
theorem proposition48RestrictedCyclicSupercuspidalDescentSingletonBranch :
    Proposition48RestrictedCyclicSupercuspidalDescentSingletonBranchStatement.{uF, uV} := by
  intro hThm12 hRig hInv hB1r hB5 hB7 hBridge
  exact proposition48RestrictedCyclicSingletonBranch hThm12 hRig hInv hB1r
    (restrictedCyclicWeakBaseChangeSupercuspidal_of_cyclicWeakBaseChangeSupercuspidal hB5)
    hB7 hBridge

end Langlands.Global.Harris
