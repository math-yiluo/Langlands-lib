import Langlands.Automorphic.CuspidalUnitaryContragredientExistenceProof
import Langlands.Automorphic.Unramified.CyclicWeakInductionGammaFromEquations
import Langlands.Automorphic.Unramified.IsobaricWeakBaseChangePairMatchingProof
import Langlands.Automorphic.Unramified.PairFamilyGammaOrderProof
import Langlands.Automorphic.Unramified.RestrictedCyclicWeakBaseChangeSupercuspidalStatement
import Langlands.Automorphic.Unramified.WeakBaseChangeConjugateDual
import Langlands.Global.Arithmetic.CyclicNormKernelCharacterProof
import Langlands.Global.Arithmetic.UnramifiedInfiniteNormCharacter
import Langlands.Global.Factors.WeakInductionPairLogLimitProof
import Langlands.Global.RankinSelberg.ComplexOrdinaryNormalizedGenerationProof
import Langlands.Global.RankinSelberg.EqualSemilocalEquationFromOrdinaryTests
import Langlands.Global.RankinSelberg.RealEqualOrdinaryPlaceTestsProof
import Langlands.Representation.RankinSelberg.NonpositivePairGammaOrder

/-! # Supercuspidal descent from the pair gamma orders under weak cyclic base change -/

noncomputable section

set_option autoImplicit false

universe uF uE uV uW

namespace Langlands.Automorphic.Unramified

open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.CompletionPadic
open Langlands.Global.CuspidalPairFunctionalEquation Langlands.Global.FunctionalEquationComparison
open Langlands.Global.HeckeFunctionalEquation Langlands.Global.RankinSelbergGlobal
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup
open CuspidalOperatorRealization Correspondence LocalFactor _root_.Polynomial RankinSelberg
open scoped NumberField

section LocalPair

variable {K : Type uF} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]

local instance pairOrdersRationalGroup (n : ℕ) : AddCommGroup (RationalInvariantFunctions K n) :=
  Submodule.addCommGroup _
local instance pairOrdersContinuousGroup (n : ℕ) : AddCommGroup (ContinuousRationalFunctions K n) :=
  Submodule.addCommGroup _
local instance pairOrdersSmoothGroup (n : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions K n) :=
  Submodule.addCommGroup _
local instance pairOrdersFormsGroup (n : ℕ) : AddCommGroup (AutomorphicForms K n) :=
  Submodule.addCommGroup _
local instance pairOrdersLocalGroup {n : ℕ} {v : FinitePlace K}
    (A : LocalRealization K n v) : AddCommGroup A.Space := Submodule.addCommGroup _

private theorem unitaryCentralCharacter_heckeDeterminantTwist
    {r : ℕ} {S : CuspidalOperatorRealization K r} (hS : HasUnitaryCentralCharacter S)
    {χ : HeckeCharacter K} (hχ : χ.IsUnitary) :
    HasUnitaryCentralCharacter (S.heckeDeterminantTwist χ) := by
  obtain ⟨ω, hω, hSω⟩ := hS
  refine ⟨χ ^ (r + 1) * ω, ?_, ?_⟩
  · intro x
    simp only [ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.pow_apply, Units.val_mul,
      Units.val_pow_eq_pow_val, norm_mul, norm_pow, hχ x, hω x, one_pow, mul_one]
  · change (S.realization.heckeDeterminantTwist χ).toFiniteRealization.HasCentralCharacter _
    rw [OperatorRealization.toFiniteRealization_heckeDeterminantTwist]
    exact S.realization.toFiniteRealization.heckeDeterminantTwist_hasCentralCharacter χ ω hSω

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem pairPolynomial_eval_ne_of_unitary
    {r t : ℕ} {S : CuspidalOperatorRealization K r} {T : CuspidalOperatorRealization K t}
    (hS : HasUnitaryCentralCharacter S) (hT : HasUnitaryCentralCharacter T)
    (P : CuspidalSpectralPresentation.{uF, uV} S) (Q : CuspidalSpectralPresentation.{uF, uV} T)
    (hP : HasIrreducibleAdmissibleComponents P) (hQ : HasIrreducibleAdmissibleComponents Q)
    (v : FinitePlace K) (ψ : NontrivialAdditiveCharacter (padicField v))
    (ν : PadicAbelian.SelfDualHaar (padicField v).canonicalTopologicalData ψ)
    {L : ℂ[X]} (hL : IsAutomorphicPairLPolynomial (padicField v) ψ ν.val
      (localClass P hP v) (localClass Q hQ v) L)
    (s : ℂ) (hs : 1 ≤ s.re) :
    L.eval (spectralPoint (residueCardinality v) s) ≠ 0 := by
  let F := padicField v
  let A := (P.localComponent v).padicObject (hP v).1 (hP v).2
  let B := (Q.localComponent v).padicObject (hQ v).1 (hQ v).2
  have hL' := (isAutomorphicPairLPolynomial_iff F A B A.obj B.obj
    (Representation.Equiv.refl _) (Representation.Equiv.refl _)).mp hL
  obtain ⟨⟨d, hd⟩, ⟨e, he⟩, hall⟩ := hL'
  have hAgen := cuspidalUnitaryLocalGenericity K r S hS P v (hP v).1 (hP v).2 ψ
  have hBgen := cuspidalUnitaryLocalGenericity K t T hT Q v (hQ v).1 (hQ v).2 ψ
  have hAu := cuspidalUnitaryLocalUnitarity K r S hS P v (hP v).1 (hP v).2
  have hBu := cuspidalUnitaryLocalUnitarity K t T hT Q v (hQ v).1 (hQ v).2
  obtain ⟨L₀, hL₀std, hL₀⟩ := genericLanglandsQuotientLFactor (residuePrime v) F ψ ν r t
    d e A.obj B.obj hd he hAgen hBgen
  rw [(hall d e hd he).unique hL₀std]
  exact UnitaryGeneric.unitaryGenericLPolynomialNonvanishing (residuePrime v) F ψ ν r t
    _ _ hAgen hAu hBgen hBu L₀ hL₀ s hs

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem gammaOrder_nonneg_of_unitaryDualPair
    {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles K)} {r t : ℕ}
    (A : AutomorphicTwistSetup.{uF, uV} ψ r t) (χ : HeckeCharacter K)
    (hχ : χ.IsUnitary)
    (hA : HasUnitaryCentralCharacter A.Td) (hA' : HasUnitaryCentralCharacter A.Td')
    (v : FinitePlace K) (s : ℝ) (hs : s ≤ 0) :
    0 ≤ meromorphicOrderAt (A.localFactors χ (.inr v)).gamma (s : ℂ) := by
  let F := padicField v
  let ν : PadicAbelian.SelfDualHaar F.canonicalTopologicalData (A.additive v) :=
    ⟨A.measure v, A.measure_spec v⟩
  let Bd := A.Pd.heckeDeterminantTwist χ⁻¹
  have hBd := A.Pd.heckeDeterminantTwist_hasIrreducibleAdmissibleComponents χ⁻¹ A.hd
  let P := (A.finiteData χ v).1
  let Pd := (A.finiteData χ v).2.1
  let ε := (A.finiteData χ v).2.2
  obtain ⟨hP, hPd, _⟩ := A.finiteData_specs χ v
  have hχi : χ⁻¹.IsUnitary := by
    intro x
    change ‖(((χ x)⁻¹ : ℂˣ) : ℂ)‖ = 1
    rw [Units.val_inv_eq_inv_val, norm_inv, hχ x, inv_one]
  have hBu := unitaryCentralCharacter_heckeDeterminantTwist hA hχi
  have hReflected : 1 ≤ (1 - (s : ℂ)).re := by
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]
    linarith
  have hPdEval : Pd.eval (spectralPoint (residueCardinality v) (1 - (s : ℂ))) ≠ 0 :=
    pairPolynomial_eval_ne_of_unitary hBu hA' Bd A.Pd' hBd A.hd' v (A.additive v) ν hPd
      _ hReflected
  have hq := FinitePairFactorChoice.one_lt_residueCardinality v
  have hOrder := meromorphicOrderAt_rationalGammaExpression (residueCardinality v)
    hq (residueReflection F) ε.1 (coe_residueReflection F) ε.2 P Pd hP.ne_zero hPd.ne_zero (s : ℂ)
  have hContinuation := rationalSpectralValue_eventuallyEq_polynomialGammaExpression
    (residueCardinality v) hq (residueReflection F) ε.1 (coe_residueReflection F) ε.2
    P Pd hPd.ne_zero (s : ℂ)
  change 0 ≤ meromorphicOrderAt
    (polynomialGammaExpression (residueCardinality v) ε.1 ε.2 P Pd) (s : ℂ)
  rw [← meromorphicOrderAt_congr hContinuation, hOrder, rootMultiplicity_eq_zero hPdEval,
    Nat.cast_zero, sub_zero]
  exact WithTop.coe_nonneg.mpr (Nat.cast_nonneg _)

end LocalPair

set_option maxHeartbeats 2400000 in
/-- The pair Euler matching and finite gamma order comparison give supercuspidal descent
in the auxiliary setting. The reflected lower factors are regular to the right of one,
so no lower twist can cancel an untwisted zero at a negative real point. -/
theorem restrictedCyclicWeakBaseChangeSupercuspidal_of_pairMatching
    (hMatching : IsobaricWeakBaseChangePairMatchingStatement.{uF, uE, uV, uW, uV, uW, 0, 0, 0, 0}) :
    RestrictedCyclicWeakBaseChangeSupercuspidalStatement.{uF, uE, uV, uW} := by
  classical
  intro F E _ _ _ _ _ _ _ _ _ hPrime v w hw _ _ _ _ r S T P hS hP _ hBC
  let : Fact (Module.finrank F E).Prime := ⟨hPrime⟩
  let : IsCyclic (E ≃ₐ[F] E) := isCyclic_of_prime_card (IsGalois.card_aut_eq_finrank F E)
  obtain ⟨η, hη⟩ := (HeckeCharacter.cyclicNormKernelCharacter.{uF, uE} F E).1
  have hT := hasUnitaryCentralCharacter_of_isWeakBaseChangeOf S T hS hBC
  obtain ⟨Sd, hSd, hSdu⟩ := cuspidalUnitaryContragredientExistence F r S hS
  obtain ⟨Td, hTd, _⟩ := cuspidalUnitaryContragredientExistence E r T hT
  obtain ⟨Q, hQ⟩ := exists_irreducibleCuspidalPresentation.{uF, uV} r S
  obtain ⟨Qd, hQd⟩ := exists_irreducibleCuspidalPresentation.{uF, uV} r Sd
  obtain ⟨R, hR⟩ := exists_irreducibleCuspidalPresentation.{uE, uW} r T
  obtain ⟨Rd, hRd⟩ := exists_irreducibleCuspidalPresentation.{uE, uW} r Td
  let A := standardCuspidalPairTwistSetup hSd (isContragredientOf_symm hSd)
    Q Qd Qd Q hQ hQd hQd hQ
  let B := standardCuspidalPairTwistSetup hTd (isContragredientOf_symm hTd)
    R Rd Rd R hR hRd hRd hR
  have hBCd := IsoClass.isWeakBaseChangeOf_of_isContragredientOf hBC hSd hTd
  let ψF := standardGlobalAdditiveCharacter F
  let ψE := standardGlobalAdditiveCharacter E
  have hEngine : EqualRankTwistEngineInputsStatement.{uF, uV} :=
    equalRankTwistEngineInputs_of_semilocalEquation
      (equalSemilocalEquationFromOrdinaryTests.{uF, uV} realEqualOrdinaryPlaceTestsPositiveRank
        (complexOrdinaryPlaceTests_of_generation complexOrdinaryNormalizedGeneration
          complexWhittakerRestrictionOnto).2)
  have hEngine' : EqualRankTwistEngineInputsStatement.{uE, uW} :=
    equalRankTwistEngineInputs_of_semilocalEquation
      (equalSemilocalEquationFromOrdinaryTests.{uE, uW} realEqualOrdinaryPlaceTestsPositiveRank
        (complexOrdinaryPlaceTests_of_generation complexOrdinaryNormalizedGeneration
          complexWhittakerRestrictionOnto).2)
  have hA := hEngine F ψF (CuspidalWhittaker.exists_adelicCharacter_ne_one F)
    (standardGlobalAdditiveCharacter_diagonal F) r A
  have hB := hEngine' E ψE (CuspidalWhittaker.exists_adelicCharacter_ne_one E)
    (standardGlobalAdditiveCharacter_diagonal E) r B
  have hmatch := hMatching F E Unit Unit Unit Unit η hη
    (fun _ => S.isoClass) (fun _ => Sd.isoClass) (fun _ => T.isoClass) (fun _ => Td.isoClass)
    (fun _ => A) (fun _ => B) (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩)
    (by simpa [IsobaricData.ofCuspidal] using
      (IsobaricData.isWeakBaseChangeOf_ofCuspidal_iff T.isoClass S.isoClass).mpr hBC)
    (by simpa [IsobaricData.ofCuspidal] using
      (IsobaricData.isWeakBaseChangeOf_ofCuspidal_iff Td.isoClass Sd.isoClass).mpr hBCd)
  have hNorm (j : ℕ) : (η ^ j).IsTrivialOnNorm E := by
    intro x
    rw [ContinuousMonoidHom.pow_apply, hη.isTrivialOnNorm x, one_pow]
  let J := Fin (Module.finrank F E)
  have hOrder (s : ℂ) : ∑ j : J, meromorphicOrderAt (A.localFactors (η ^ (j : ℕ)) (.inr v)).gamma s =
      meromorphicOrderAt (B.localFactors 1 (.inr w.1)).gamma s := by
    have h := pairRankFamilyGammaOrder (fun _ : (Unit × Unit) × J => A)
      (fun p => η ^ (p.2 : ℕ)) (fun _ : Unit × Unit => B) (fun _ => hA) (fun _ => hB)
      (fun p => (hNorm (p.2 : ℕ)).hasPrescribedInfinityComponent_one) hmatch v s
    have hFibre : (Finset.univ : Finset (FinitePlacesAbove E v)) = {w} := by
      ext q
      simp [hw q]
    rw [hFibre, Finset.sum_singleton] at h
    simpa [Fintype.sum_prod_type] using h
  have hLowerBound (s : ℝ) (hs : s ≤ 0) :
      meromorphicOrderAt (A.localFactors 1 (.inr v)).gamma (s : ℂ) ≤
        meromorphicOrderAt (B.localFactors 1 (.inr w.1)).gamma (s : ℂ) := by
    rw [← hOrder]
    let j₀ : J := ⟨0, hPrime.pos⟩
    have hn (j : J) : 0 ≤ meromorphicOrderAt (A.localFactors (η ^ (j : ℕ)) (.inr v)).gamma
        (s : ℂ) :=
      gammaOrder_nonneg_of_unitaryDualPair A (η ^ (j : ℕ))
        (WeakInductionPairLog.isUnitary_of_hasFiniteOrder ((hNorm (j : ℕ)).hasFiniteOrder E))
        hSdu hS v s hs
    simpa [j₀] using Finset.single_le_sum (f := fun j : J =>
      meromorphicOrderAt (A.localFactors (η ^ (j : ℕ)) (.inr v)).gamma (s : ℂ))
      (fun j _ => hn j) (Finset.mem_univ j₀)
  obtain ⟨H, hH, hEvalH⟩ := standardCuspidalPairTwistSetup_dualPair_gamma
    hTd (isContragredientOf_symm hTd) R Rd Rd R hR hRd hRd hR w.1 P P hP.1 hP.1 hP.2.1
  obtain ⟨G, hG, hEvalG⟩ := standardCuspidalPairTwistSetup_dualPair_gamma
    hSd (isContragredientOf_symm hSd) Q Qd Qd Q hQ hQd hQd hQ v Q Q
    (hQ v).1 (hQ v).1 (hQ v).2
  have hPu := cuspidalUnitaryLocalUnitarity E r T hT P w.1 hP.1 hP.2.1
  let νw := (⟨B.measure w.1, B.measure_spec w.1⟩ :
    PadicAbelian.SelfDualHaar (padicField w.1).canonicalTopologicalData (B.additive w.1))
  have hTop := unitarySupercuspidalLocalDualPairGammaOrders (P.localComponent w.1)
    (P.localComponent w.1) hP hP hPu hPu (B.additive w.1) νw H hH
  have hTopZero : meromorphicOrderAt (B.localFactors 1 (.inr w.1)).gamma 0 = 1 := by
    rw [← hEvalH]
    simpa using hTop.2
  have hGneg (s : ℝ) (hs : s < 0) : meromorphicOrderAt
      (rationalSpectralValue (residueCardinality v) G) (s : ℂ) ≤ 0 := by
    rw [hEvalG]
    apply (hLowerBound s hs.le).trans
    rw [← hEvalH]
    exact hTop.1 s hs.ne
  have hGzero : meromorphicOrderAt (rationalSpectralValue (residueCardinality v) G) 0 ≤ 1 := by
    rw [hEvalG, ← hTopZero]
    simpa using hLowerBound 0 le_rfl
  let νv := (⟨A.measure v, A.measure_spec v⟩ :
    PadicAbelian.SelfDualHaar (padicField v).canonicalTopologicalData (A.additive v))
  let π := (Q.localComponent v).padicObject (hQ v).1 (hQ v).2
  have hπ := cuspidalUnitaryLocalGenericity F r S hS Q v (hQ v).1 (hQ v).2 (A.additive v)
  have hπu := cuspidalUnitaryLocalUnitarity F r S hS Q v (hQ v).1 (hQ v).2
  have hsc := supercuspidal_of_selfPairGammaOrder_on_nonpos (padicField v) (A.additive v) νv
    π.obj hπ hπu hG hGneg hGzero
  exact ⟨S, Q, rfl, (isSupercuspidal_iff_padicObject (Q.localComponent v) (hQ v).1 (hQ v).2).mpr hsc⟩

/-- Restricted supercuspidal descent by the local pair gamma order comparison. -/
theorem restrictedCyclicWeakBaseChangeSupercuspidal_by_pairOrders :
    RestrictedCyclicWeakBaseChangeSupercuspidalStatement.{uF, uE, uV, uW} :=
  restrictedCyclicWeakBaseChangeSupercuspidal_of_pairMatching isobaricWeakBaseChangePairMatching

end Langlands.Automorphic.Unramified
