import Langlands.Global.GeneralLinearResidualBlockSwapQuotientPairing
import Langlands.Global.GeneralLinearResidualCompletedPairGrowth

/-! # Multiplying quotient estimates in the completed normalization -/

noncomputable section

set_option autoImplicit false
open Filter Set NumberField
open scoped Topology
universe u uQ

namespace Langlands.ComplexAnalysis

open LocalFactor.Archimedean (HasStripExponentialGrowth)

variable {f g : ℂ → ℂ}

private theorem eventually_ne_zero_of_entire (hf : Differentiable ℂ f) (hn : ∃ z, f z ≠ 0) :
    ∀ᶠ z in codiscrete ℂ, f z ≠ 0 := by
  obtain ⟨z, hz⟩ := hn
  have ha : AnalyticOnNhd ℂ f univ := fun w _ => hf.analyticAt w
  rcases ha.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with h | h
  · exact (hz (h (mem_univ z))).elim
  · exact h

theorem HasRightQuotientGrowth.congr (hf : HasRightQuotientGrowth f)
    (he : f =ᶠ[codiscrete ℂ] g) : HasRightQuotientGrowth g := by
  obtain ⟨D, N, hd, hn, hD, hN, h⟩ := hf
  exact ⟨D, N, hd, hn, hD, hN, ((EventuallyEq.refl _ D).mul he.symm).trans h⟩

theorem HasRightQuotientGrowth.of_strip (hf : HasStripExponentialGrowth f) :
    HasRightQuotientGrowth f :=
  ⟨1, f, differentiable_const _, ⟨0, one_ne_zero⟩, HasStripExponentialGrowth.const _,
    HasRightStripExponentialGrowth.of_strip hf, by rw [one_mul]⟩

theorem HasRightQuotientGrowth.const (c : ℂ) : HasRightQuotientGrowth (fun _ => c) :=
  .of_strip (HasStripExponentialGrowth.const _)

theorem HasRightQuotientGrowth.mul (hf : HasRightQuotientGrowth f)
    (hg : HasRightQuotientGrowth g) : HasRightQuotientGrowth (f * g) := by
  obtain ⟨D, M, hd, hn, hD, hM, h⟩ := hf
  obtain ⟨E, N, he, hn', hE, hN, h'⟩ := hg
  refine ⟨D * E, M * N, hd.mul he, ?_, hD.mul hE, hM.mul hN, ?_⟩
  · obtain ⟨z, hz, hz'⟩ := ((eventually_ne_zero_of_entire hd hn).and
      (eventually_ne_zero_of_entire he hn')).filter_mono (nhdsNE_le_codiscrete (0 : ℂ)) |>.exists
    exact ⟨z, mul_ne_zero hz hz'⟩
  · rw [mul_mul_mul_comm]
    exact h.mul h'

/-- Quotient bounds form an algebra even though different factors may
use different exceptional sets and entire denominators. -/
def rightQuotientGrowthAlgebra : Subalgebra ℂ (ℂ → ℂ) where
  carrier := {f | HasRightQuotientGrowth f}
  mul_mem' := fun hf hg => HasRightQuotientGrowth.mul hf hg
  add_mem' := fun hf hg => HasRightQuotientGrowth.add hf hg
  algebraMap_mem' := fun c => HasRightQuotientGrowth.const c
  zero_mem' := HasRightQuotientGrowth.const 0
  one_mem' := HasRightQuotientGrowth.const 1

theorem HasRightQuotientGrowth.sum {ι : Type*} (s : Finset ι) {x : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, HasRightQuotientGrowth (x i)) :
    HasRightQuotientGrowth (fun z => ∑ i ∈ s, x i z) := by
  rw [← show (∑ i ∈ s, x i) = (fun z => ∑ i ∈ s, x i z) by funext z; rw [Finset.sum_apply]]
  exact rightQuotientGrowthAlgebra.sum_mem h

theorem HasRightQuotientGrowth.prod {ι : Type*} (s : Finset ι) {x : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, HasRightQuotientGrowth (x i)) :
    HasRightQuotientGrowth (fun z => ∏ i ∈ s, x i z) := by
  rw [← show (∏ i ∈ s, x i) = (fun z => ∏ i ∈ s, x i z) by funext z; rw [Finset.prod_apply]]
  exact rightQuotientGrowthAlgebra.prod_mem h

theorem HasRightQuotientGrowth.div_entire (hf : HasRightQuotientGrowth f)
    (ha : Differentiable ℂ g) (hg : HasStripExponentialGrowth g) :
    HasRightQuotientGrowth (f / g) := by
  by_cases hn : ∃ z, g z ≠ 0
  · rw [div_eq_mul_inv]
    refine hf.mul ⟨g, 1, ha, hn, hg, HasRightStripExponentialGrowth.of_strip
      (HasStripExponentialGrowth.const _), ?_⟩
    filter_upwards [eventually_ne_zero_of_entire ha hn] with z hz
    exact mul_inv_cancel₀ hz
  · push Not at hn
    have he : f / g = 0 := by ext z; simp [hn z]
    rw [he]
    exact HasRightQuotientGrowth.const 0

theorem HasRightQuotientGrowth.of_mul_entire (hf : HasRightQuotientGrowth (g * f))
    (ha : Differentiable ℂ g) (hn : ∃ z, g z ≠ 0) (hg : HasStripExponentialGrowth g) :
    HasRightQuotientGrowth f := by
  apply (hf.div_entire ha hg).congr
  filter_upwards [eventually_ne_zero_of_entire ha hn] with z hz
  exact mul_div_cancel_left₀ _ hz

end Langlands.ComplexAnalysis

namespace Langlands.Global.GeneralLinearResidual

open Langlands.ComplexAnalysis CuspidalPairPoles
open Automorphic (CuspidalOperatorRealization CuspidalSpectralPresentation)
open CuspidalPairFunctionalEquation LocalFactor.Archimedean
open private growth_id growth_pair from Langlands.Global.GeneralLinearResidualRankOneQuotientGrowth

theorem hasRightQuotientGrowth_of_normalized_quotient {Λ E M : ℂ → ℂ} {cond : Prop}
    (hp : HasSimplePoleProfile Λ cond) (hb : IsBoundedInVerticalStrips Λ) (h₂ : Λ 2 ≠ 0)
    (he : ∀ s : ℂ, AnalyticAt ℂ E s ∧ E s ≠ 0) (hg : HasStripExponentialGrowth E)
    (hn : HasRightQuotientGrowth (fun z => M z / rankOneNormalizingScalar Λ E z)) :
    HasRightQuotientGrowth M := by
  obtain ⟨ha, hnz, hG⟩ := rankOneEntireDenominator_spec hp hb h₂ he hg
  have h₁ := growth_id.add (HasStripExponentialGrowth.const 1)
  have hF := HasRightQuotientGrowth.of_strip ((h₁.mul growth_id).mul (growth_pair hb))
  apply HasRightQuotientGrowth.of_mul_entire _ ha ⟨1, hnz⟩ hG
  exact (hF.mul hn).congr (rankOneEntireDenominator_mul hp h₂ he (EventuallyEq.refl _ _)).symm

variable {F : Type u} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
  {r t : ℕ} {T Td : CuspidalOperatorRealization F r} {T' Td' : CuspidalOperatorRealization F t}
  {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles F)}
  {P : CuspidalSpectralPresentation.{u, uQ} T} {P' : CuspidalSpectralPresentation.{u, uQ} T'}
  {Pd : CuspidalSpectralPresentation.{u, uQ} Td} {Pd' : CuspidalSpectralPresentation.{u, uQ} Td'}
  {h : HasIrreducibleAdmissibleComponents P} {h' : HasIrreducibleAdmissibleComponents P'}
  {hd : HasIrreducibleAdmissibleComponents Pd} {hd' : HasIrreducibleAdmissibleComponents Pd'}

variable (e : FinitePairFactorChoice ψ P P' Pd Pd' h h' hd hd') (S : Finset (FinitePlace F))
    (dR dR' : {v : InfinitePlace F // v.IsReal} → List RealBlock)
    (dC dC' : {v : InfinitePlace F // v.IsComplex} → List ComplexCharacterData)
    (aR : {v : InfinitePlace F // v.IsReal} → ℝˣ)
    (aC : {v : InfinitePlace F // v.IsComplex} → ℂˣ)

theorem hasRightQuotientGrowth_of_completedPair_quotient
    (hT : IsTrivialOnSplitCentre T) (hT' : IsTrivialOnSplitCentre T')
    (bR bR' : {v : InfinitePlace F // v.IsReal} → List RealBlock)
    (bC bC' : {v : InfinitePlace F // v.IsComplex} → List ComplexCharacterData)
    {Λ M : ℂ → ℂ} {cond : Prop}
    (hc : (FinitePairLChoice.ofFactorChoice e).IsCompletedLFunction
      (archimedeanPairProduct bR bR' bC bC') Λ)
    (hp : HasSimplePoleProfile Λ cond) (hb : IsBoundedInVerticalStrips Λ)
    (hn : HasRightQuotientGrowth (fun z => M z / rankOneNormalizingScalar Λ
      (completedPairEpsilonProduct e S dR dR' dC dC' aR aC) z)) :
    HasRightQuotientGrowth M := by
  have h₂ := (completedPair_analyticAt_and_ne_zero_of_one_lt_re hT hT'
    (FinitePairLChoice.ofFactorChoice e) bR bR' bC bC' hp hc (s := 2) (by norm_num)).2
  exact hasRightQuotientGrowth_of_normalized_quotient hp hb h₂
    (analyticAt_and_ne_zero_completedPairEpsilonProduct e S dR dR' dC dC' aR aC)
    (hasStripExponentialGrowth_completedPairEpsilonProduct e S dR dR' dC dC' aR aC) hn

end Langlands.Global.GeneralLinearResidual
