import Langlands.Global.Factors.CuspidalPairAbsoluteConvergence
import Langlands.Global.Factors.CuspidalPairPartialContinuation
import Langlands.Global.Factors.CuspidalPairPoleFiniteEuler
import Langlands.Global.Factors.CuspidalPairPoleProof
import Langlands.Global.Factors.CuspidalSplitCentreUnitaryProof

/-! # Completed cuspidal pair functions on the open right half-plane

Multiplication by the entire denominators of the omitted finite and infinite
factors identifies the completed and partial meromorphic functions. The
partial product is nonzero on `Re s > 1` by absolute convergence of its
logarithmic Euler series. The completed pole profile makes the completed
function holomorphic there, so it too is nonzero.
-/

noncomputable section

set_option autoImplicit false

open Filter NumberField Set
open scoped Topology

universe u uQ

namespace Langlands.Global.CuspidalPairPoles

open Automorphic (CuspidalOperatorRealization CuspidalSpectralPresentation)
open CuspidalPairBoundaryNonvanishing CuspidalPairPartialContinuation LocalFactor.Archimedean
open CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents residueCardinality)
open CuspidalPairFunctionalEquation.FinitePairFactorChoice (one_lt_residueCardinality)

variable {F : Type u} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
  {r t : ℕ} {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
  {P : CuspidalSpectralPresentation.{u, uQ} T} {P' : CuspidalSpectralPresentation.{u, uQ} T'}
  {h : HasIrreducibleAdmissibleComponents P} {h' : HasIrreducibleAdmissibleComponents P'}

/-- The product of the denominators of the factors omitted from the partial pair
Euler product at the finite places of `S` and at all archimedean places. -/
def omittedPairDenominator (c : FinitePairLChoice P P' h h') (S : Finset (FinitePlace F))
    (dR dR' : {v : InfinitePlace F // v.IsReal} → List RealBlock)
    (dC dC' : {v : InfinitePlace F // v.IsComplex} → List ComplexCharacterData) (s : ℂ) : ℂ := by
  classical
  exact ((∏ v, (realPairLFactor (dR v) (dR' v)).denominator s) *
    (∏ v, (complexPairLFactor (dC v) (dC' v)).denominator s)) *
      ∏ v ∈ S, (c.lPolynomial v).eval (RankinSelberg.spectralPoint (residueCardinality v) s)

theorem analyticAt_omittedPairDenominator (c : FinitePairLChoice P P' h h')
    (S : Finset (FinitePlace F)) (dR dR' : {v : InfinitePlace F // v.IsReal} → List RealBlock)
    (dC dC' : {v : InfinitePlace F // v.IsComplex} → List ComplexCharacterData) (s : ℂ) :
    AnalyticAt ℂ (omittedPairDenominator c S dR dR' dC dC') s := by
  classical
  unfold omittedPairDenominator
  exact ((Finset.analyticAt_fun_prod _ fun v _ =>
    (realPairLFactor (dR v) (dR' v)).entire.analyticAt s).fun_mul
      (Finset.analyticAt_fun_prod _ fun v _ =>
        (complexPairLFactor (dC v) (dC' v)).entire.analyticAt s)).fun_mul
    (Finset.analyticAt_fun_prod _ fun v _ => RankinSelberg.analyticAt_polynomial_spectralPoint _
      (one_lt_residueCardinality v) (c.lPolynomial v) s)

private theorem eventually_finset_prod_ne_zero {ι : Type*} (S : Finset ι) (D : ι → ℂ → ℂ)
    (z : ℂ) (hD : ∀ i ∈ S, ∀ᶠ s in 𝓝[≠] z, D i s ≠ 0) :
    ∀ᶠ s in 𝓝[≠] z, ∏ i ∈ S, D i s ≠ 0 := by
  filter_upwards [(eventually_all_finset S).mpr hD] with s hs
  exact Finset.prod_ne_zero_iff.mpr hs

private theorem omittedPairDenominator_eventually_ne_zero (c : FinitePairLChoice P P' h h')
    (S : Finset (FinitePlace F)) (dR dR' : {v : InfinitePlace F // v.IsReal} → List RealBlock)
    (dC dC' : {v : InfinitePlace F // v.IsComplex} → List ComplexCharacterData) (z : ℂ) :
    ∀ᶠ s in 𝓝[≠] z, omittedPairDenominator c S dR dR' dC dC' s ≠ 0 := by
  classical
  have hR := eventually_finset_prod_ne_zero Finset.univ
    (fun v => (realPairLFactor (dR v) (dR' v)).denominator) z
    (fun v _ => (realPairLFactor (dR v) (dR' v)).denominator_eventually_ne_zero z)
  have hC := eventually_finset_prod_ne_zero Finset.univ
    (fun v => (complexPairLFactor (dC v) (dC' v)).denominator) z
    (fun v _ => (complexPairLFactor (dC v) (dC' v)).denominator_eventually_ne_zero z)
  have hF := eventually_finset_prod_ne_zero S (fun v s =>
    (c.lPolynomial v).eval (RankinSelberg.spectralPoint (residueCardinality v) s)) z
    (fun v _ => RankinSelberg.polynomial_spectralPoint_eventually_ne_zero _
      (one_lt_residueCardinality v) _ (c.lPolynomial_spec v).ne_zero z)
  filter_upwards [hR, hC, hF] with s hsR hsC hsF
  exact mul_ne_zero (mul_ne_zero hsR hsC) hsF

private theorem omittedPairDenominator_mul_completed_factor (c : FinitePairLChoice P P' h h')
    (S : Finset (FinitePlace F)) (dR dR' : {v : InfinitePlace F // v.IsReal} → List RealBlock)
    (dC dC' : {v : InfinitePlace F // v.IsComplex} → List ComplexCharacterData) {s : ℂ}
    (hs : omittedPairDenominator c S dR dR' dC dC' s ≠ 0) :
    omittedPairDenominator c S dR dR' dC dC' s *
      (archimedeanPairProduct dR dR' dC dC' s * ∏ v ∈ S, c.finiteL v s) = 1 := by
  classical
  have heq : archimedeanPairProduct dR dR' dC dC' s * (∏ v ∈ S, c.finiteL v s) =
      (omittedPairDenominator c S dR dR' dC dC' s)⁻¹ := by
    simp only [archimedeanPairProduct, omittedPairDenominator, FinitePairLChoice.finiteL,
      Finset.prod_inv_distrib, mul_inv_rev, mul_comm]
  rw [heq, mul_inv_cancel₀ hs]

/-- Multiplying any meromorphic completed continuation by the omitted local
factor denominators gives the supplied meromorphic partial continuation,
as an equality of punctured germs at each point. -/
theorem omittedPairDenominator_mul_meromorphicEq_partial
    (c : FinitePairLChoice P P' h h') (S : Finset (FinitePlace F))
    (hP : P.exceptional ⊆ S) (hP' : P'.exceptional ⊆ S)
    (dR dR' : {v : InfinitePlace F // v.IsReal} → List RealBlock)
    (dC dC' : {v : InfinitePlace F // v.IsComplex} → List ComplexCharacterData)
    {Λ L : ℂ → ℂ} (hΛ : Meromorphic Λ)
    (hc : c.IsCompletedLFunction (archimedeanPairProduct dR dR' dC dC') Λ)
    (hL : IsPartialPairLFunction P P' hP hP' L) :
    FunctionalEquationComparison.MeromorphicEq (fun s =>
      omittedPairDenominator c S dR dR' dC dC' s * Λ s) L := by
  classical
  let D := omittedPairDenominator c S dR dR' dC dC'
  let C := fun s => D s * Λ s
  have hC : Meromorphic C := fun z =>
    (analyticAt_omittedPairDenominator c S dR dR' dC dC' z).meromorphicAt.mul (hΛ z)
  have hLm := meromorphicOn_univ.mp hL.1
  obtain ⟨σ, hσ⟩ := hc
  obtain ⟨τ, hτ⟩ := hL.2
  let z₀ : ℂ := ((max σ τ + 1 : ℝ) : ℂ)
  have hz₀ : max σ τ < z₀.re := by simp [z₀]
  have hnear : ∀ᶠ s in 𝓝[≠] z₀, max σ τ < s.re := by
    have hnhds : ∀ᶠ s in 𝓝 z₀, max σ τ < s.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz₀
    exact hnhds.filter_mono nhdsWithin_le_nhds
  have heq₀ : C =ᶠ[𝓝[≠] z₀] L := by
    filter_upwards [hnear, omittedPairDenominator_eventually_ne_zero c S dR dR' dC dC' z₀]
      with s hs hD
    obtain ⟨_, p, hp, hvalue⟩ := hσ s ((le_max_left _ _).trans_lt hs)
    have hp' : HasProd (fun v : {v : FinitePlace F // v ∉ S} => c.finiteL v.1 s) (L s) :=
      (hτ s ((le_max_right _ _).trans_lt hs)).2.congr_fun
        (fun v => c.finiteL_eq_partialEulerFactor hP hP' v s)
    have heuler := (S.hasProd (fun v => c.finiteL v s)).mul_compl hp'
    change D s * Λ s = L s
    rw [hvalue, hp.unique heuler, ← mul_assoc (archimedeanPairProduct dR dR' dC dC' s),
      ← mul_assoc,
      omittedPairDenominator_mul_completed_factor c S dR dR' dC dC' hD, one_mul]
  have hzero : meromorphicOrderAt (C - L) z₀ = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr ((eventuallyEq_iff_sub).mp heq₀)
  intro z
  have hz := (hC.sub hLm).meromorphicOn.meromorphicOrderAt_eq_top_of_isPreconnected
    isPreconnected_univ (mem_univ z₀) (mem_univ z) hzero
  exact (eventuallyEq_iff_sub).mpr (meromorphicOrderAt_eq_top_iff.mp hz)

private theorem analyticAt_of_poleProfile {Λ : ℂ → ℂ} {cond : Prop}
    (hΛ : HasSimplePoleProfile Λ cond) {s : ℂ} (hs : s ∉ ({0, 1} : Set ℂ)) :
    AnalyticAt ℂ Λ s :=
  hΛ.1.analyticAt (((Set.finite_singleton (1 : ℂ)).insert 0).isClosed.isOpen_compl.mem_nhds hs)

/-- For split-centre-trivial cuspidal realizations, every certified completed
pair function with the two-point pole profile is holomorphic and nonzero on
`Re s > 1`. -/
theorem completedPair_analyticAt_and_ne_zero_of_one_lt_re
    (hT : IsTrivialOnSplitCentre T) (hT' : IsTrivialOnSplitCentre T')
    (c : FinitePairLChoice P P' h h')
    (dR dR' : {v : InfinitePlace F // v.IsReal} → List RealBlock)
    (dC dC' : {v : InfinitePlace F // v.IsComplex} → List ComplexCharacterData)
    {Λ : ℂ → ℂ} {cond : Prop} (hΛ : HasSimplePoleProfile Λ cond)
    (hc : c.IsCompletedLFunction (archimedeanPairProduct dR dR' dC dC') Λ)
    {s : ℂ} (hs : 1 < s.re) : AnalyticAt ℂ Λ s ∧ Λ s ≠ 0 := by
  classical
  have hΛm : Meromorphic Λ := by
    intro z
    by_cases hz : z ∈ ({0, 1} : Set ℂ)
    · exact (hΛ.2 z hz).1
    · exact (analyticAt_of_poleProfile hΛ hz).meromorphicAt
  have hPoly := partialPairContinuationReduction.{u, uQ} cuspidalPairAbsoluteConvergence
  have hPartial := hPoly.1 cuspidalPairPole F
  let S := P.exceptional ∪ P'.exceptional
  have hP : P.exceptional ⊆ S := Finset.subset_union_left
  have hP' : P'.exceptional ⊆ S := Finset.subset_union_right
  obtain ⟨L, hLexp, hL, hLa, -⟩ := hPartial r t T T'
    (cuspidalSplitCentreUnitaryCentralCharacter F r T hT)
    (cuspidalSplitCentreUnitaryCentralCharacter F t T' hT') hT hT' P P' h h' S hP hP'
  have hs₀ : s ≠ 0 := fun he => by norm_num [he] at hs
  have hs₁ : s ≠ 1 := fun he => by norm_num [he] at hs
  have hAnalytic := analyticAt_of_poleProfile hΛ (s := s) (by simp [hs₀, hs₁])
  have hC := (analyticAt_omittedPairDenominator c S dR dR' dC dC' s).fun_mul hAnalytic
  have heq := omittedPairDenominator_mul_meromorphicEq_partial
    c S hP hP' dR dR' dC dC' hΛm hc hL s
  have he := ((hC.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    (hLa s hs₀ hs₁).continuousAt).mp heq).eq_of_nhds
  exact ⟨hAnalytic, right_ne_zero_of_mul (he.trans_ne ((hLexp s hs).trans_ne
    (Complex.exp_ne_zero _)))⟩

end Langlands.Global.CuspidalPairPoles
