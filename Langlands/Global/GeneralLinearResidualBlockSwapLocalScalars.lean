import Langlands.Global.GeneralLinearResidualBlockSwapCompletedNormalization
import Langlands.Global.Factors.CuspidalPairCompletedEquationTransfer
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizingFactor
import Langlands.Representation.NormalizedIntertwining.NormalizingFactor

/-! # The omitted completed scalar as a product of local normalizing ratios -/

noncomputable section

open NumberField
open scoped Classical

set_option autoImplicit false

universe u uQ

namespace Langlands.Global.GeneralLinearResidual

open Automorphic (CuspidalOperatorRealization CuspidalSpectralPresentation)
open CuspidalPairPoles
open CuspidalPairFunctionalEquation
open CuspidalPairBoundaryNonvanishing (IsPartialPairLFunction)
open FunctionalEquationComparison (MeromorphicEq)
open CompletionPadic (padicField)
open LocalFactor.Archimedean
open Langlands.GeneralLinear (permutationInversions)
open Langlands.NormalizedIntertwining (normalizingNumerator normalizingDenominator)
open Langlands.NormalizedIntertwining.Archimedean (realParameterSystem complexParameterSystem)

local notation "τ" => Equiv.swap (0 : Fin 2) 1

variable {F : Type u} [Field F] [NumberField F]

/-- The product of the local ratios of normalizing numerator to normalizing denominator
for the two-block swap. The finite product ranges over `S`. -/
def blockSwapLocalScalarProduct (S : Finset (FinitePlace F))
    (dR : {v : InfinitePlace F // v.IsReal} → Fin 2 → List RealBlock)
    (dC : {v : InfinitePlace F // v.IsComplex} → Fin 2 → List ComplexCharacterData)
    (aR : {v : InfinitePlace F // v.IsReal} → ℝˣ)
    (aC : {v : InfinitePlace F // v.IsComplex} → ℂˣ)
    (L : FinitePlace F → Fin 2 → Fin 2 → Polynomial ℂ)
    (ε : FinitePlace F → Fin 2 → Fin 2 → ℂˣ × ℤ) (s : Fin 2 → ℂ) : ℂ :=
  ((∏ v, Langlands.NormalizedIntertwining.Archimedean.normalizingNumerator
        realParameterSystem τ (dR v) s /
      Langlands.NormalizedIntertwining.Archimedean.normalizingDenominator
        realParameterSystem τ (dR v) (aR v) s) *
    (∏ v, Langlands.NormalizedIntertwining.Archimedean.normalizingNumerator
        complexParameterSystem τ (dC v) s /
      Langlands.NormalizedIntertwining.Archimedean.normalizingDenominator
        complexParameterSystem τ (dC v) (aC v) s)) *
    ∏ v ∈ S, normalizingNumerator (padicField v).canonicalTopologicalData τ (L v) s /
      normalizingDenominator (padicField v).canonicalTopologicalData τ (L v) (ε v) s

variable [CompactSpace (AdeleQuotient F)] {r t : ℕ}
  {T Td : CuspidalOperatorRealization F r} {T' Td' : CuspidalOperatorRealization F t}
  {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles F)}
  {P : CuspidalSpectralPresentation.{u, uQ} T} {P' : CuspidalSpectralPresentation.{u, uQ} T'}
  {Pd : CuspidalSpectralPresentation.{u, uQ} Td} {Pd' : CuspidalSpectralPresentation.{u, uQ} Td'}
  {h : HasIrreducibleAdmissibleComponents P} {h' : HasIrreducibleAdmissibleComponents P'}
  {hd : HasIrreducibleAdmissibleComponents Pd} {hd' : HasIrreducibleAdmissibleComponents Pd'}

/-- With the pair data used in the completion, the omitted scalar is the product of the
local two-block normalizing ratios. The archimedean pair uses the dual parameters of the
second block. The equality is between the quotient formulas, with totalized division. -/
theorem blockSwapOmittedScalar_eq_localScalarProduct
    (e : FinitePairFactorChoice ψ P P' Pd Pd' h h' hd hd') (S : Finset (FinitePlace F))
    (dR : {v : InfinitePlace F // v.IsReal} → Fin 2 → List RealBlock)
    (dC : {v : InfinitePlace F // v.IsComplex} → Fin 2 → List ComplexCharacterData)
    (aR : {v : InfinitePlace F // v.IsReal} → ℝˣ)
    (aC : {v : InfinitePlace F // v.IsComplex} → ℂˣ)
    (L : FinitePlace F → Fin 2 → Fin 2 → Polynomial ℂ)
    (ε : FinitePlace F → Fin 2 → Fin 2 → ℂˣ × ℤ)
    (hL : ∀ v ∈ S, L v 0 1 = e.lPolynomial v) (hε : ∀ v ∈ S, ε v 0 1 = e.epsilon v)
    (s : Fin 2 → ℂ) :
    blockSwapOmittedScalar (omittedPairDenominator (FinitePairLChoice.ofFactorChoice e) S
        (fun v => dR v 0) (fun v => (dR v 1).map realParameterSystem.dual)
        (fun v => dC v 0) (fun v => (dC v 1).map complexParameterSystem.dual))
      (completedPairEpsilonProduct e S
        (fun v => dR v 0) (fun v => (dR v 1).map realParameterSystem.dual)
        (fun v => dC v 0) (fun v => (dC v 1).map complexParameterSystem.dual) aR aC)
      (s 0 - s 1) = blockSwapLocalScalarProduct S dR dC aR aC L ε s := by
  have hInv : permutationInversions 2 τ = {(0, 1)} := by decide
  unfold blockSwapLocalScalarProduct
  simp only [Langlands.NormalizedIntertwining.Archimedean.normalizingNumerator,
    Langlands.NormalizedIntertwining.Archimedean.normalizingDenominator,
    normalizingNumerator, normalizingDenominator, hInv, Finset.prod_singleton,
    Finset.prod_div_distrib, Finset.prod_mul_distrib]
  have hFinNum :
      (∏ v ∈ S, (L v 0 1).eval
        (RankinSelberg.spectralPoint (residueCardinality v) (1 + s 0 - s 1))) =
      ∏ v ∈ S, (e.lPolynomial v).eval
        (RankinSelberg.spectralPoint (residueCardinality v) (s 0 - s 1 + 1)) := by
    refine Finset.prod_congr rfl fun v hv => ?_
    rw [hL v hv, add_sub_assoc, add_comm 1]
  have hFinDen :
      (∏ v ∈ S, (L v 0 1).eval
        (RankinSelberg.spectralPoint (residueCardinality v) (s 0 - s 1))) =
      ∏ v ∈ S, (e.lPolynomial v).eval
        (RankinSelberg.spectralPoint (residueCardinality v) (s 0 - s 1)) :=
    Finset.prod_congr rfl fun v hv => by rw [hL v hv]
  have hFinEps :
      (∏ v ∈ S, RankinSelberg.epsilonMonomial (residueCardinality v) (ε v 0 1).1
        (ε v 0 1).2 (s 0 - s 1)) = ∏ v ∈ S, e.finiteEpsilon v (s 0 - s 1) :=
    Finset.prod_congr rfl fun v hv => by rw [hε v hv]; rfl
  rw [hFinNum, hFinDen, hFinEps]
  simp only [blockSwapOmittedScalar, omittedPairDenominator, FinitePairLChoice.ofFactorChoice,
    completedPairEpsilonProduct, archimedeanPairEpsilonProduct,
    realParameterSystem, complexParameterSystem, add_sub_assoc]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring_nf

/-- The completed rank-one scalar agrees, as meromorphic germs, with the partial Euler-product
ratio times the product of the selected local normalizing ratios. The parameter is `(z, 0)`. -/
theorem rankOneNormalizingScalar_meromorphicEq_partial_mul_localScalarProduct
    (e : FinitePairFactorChoice ψ P P' Pd Pd' h h' hd hd') {S : Finset (FinitePlace F)}
    {hP : P.exceptional ⊆ S} {hP' : P'.exceptional ⊆ S}
    (dR : {v : InfinitePlace F // v.IsReal} → Fin 2 → List RealBlock)
    (dC : {v : InfinitePlace F // v.IsComplex} → Fin 2 → List ComplexCharacterData)
    (aR : {v : InfinitePlace F // v.IsReal} → ℝˣ)
    (aC : {v : InfinitePlace F // v.IsComplex} → ℂˣ)
    (L : FinitePlace F → Fin 2 → Fin 2 → Polynomial ℂ)
    (ε : FinitePlace F → Fin 2 → Fin 2 → ℂˣ × ℤ)
    (hL : ∀ v ∈ S, L v 0 1 = e.lPolynomial v) (hε : ∀ v ∈ S, ε v 0 1 = e.epsilon v)
    {Λ Lp : ℂ → ℂ} (hΛ : Meromorphic Λ)
    (hc : (FinitePairLChoice.ofFactorChoice e).IsCompletedLFunction
      (archimedeanPairProduct (fun v => dR v 0) (fun v => (dR v 1).map realParameterSystem.dual)
        (fun v => dC v 0) (fun v => (dC v 1).map complexParameterSystem.dual)) Λ)
    (hLp : IsPartialPairLFunction P P' hP hP' Lp) :
    MeromorphicEq (rankOneNormalizingScalar Λ (completedPairEpsilonProduct e S
        (fun v => dR v 0) (fun v => (dR v 1).map realParameterSystem.dual)
        (fun v => dC v 0) (fun v => (dC v 1).map complexParameterSystem.dual) aR aC))
      (fun z => (Lp z / Lp (z + 1)) * blockSwapLocalScalarProduct S dR dC aR aC L ε ![z, 0]) := by
  have hE z := (analyticAt_and_ne_zero_completedPairEpsilonProduct e S
    (fun v => dR v 0) (fun v => (dR v 1).map realParameterSystem.dual)
    (fun v => dC v 0) (fun v => (dC v 1).map complexParameterSystem.dual)
    aR aC z).1.meromorphicAt
  have hscalar := rankOneNormalizingScalar_meromorphicEq_of_completedPair
    (FinitePairLChoice.ofFactorChoice e) _ _ _ _ hΛ hE hc hLp
  intro z
  filter_upwards [hscalar z] with w hw
  have hprod := blockSwapOmittedScalar_eq_localScalarProduct e S dR dC aR aC L ε hL hε ![w, 0]
  have hline : (![w, 0] : Fin 2 → ℂ) 0 - (![w, 0] : Fin 2 → ℂ) 1 = w := by simp
  rw [hline] at hprod
  exact hw.trans (congrArg (fun c => (Lp w / Lp (w + 1)) * c) hprod)

end Langlands.Global.GeneralLinearResidual
