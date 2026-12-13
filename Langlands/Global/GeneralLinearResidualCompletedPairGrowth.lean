import Batteries.Tactic.OpenPrivate
import Langlands.Global.GeneralLinearResidualRankOneQuotientGrowth
import Langlands.Global.Factors.CuspidalPairCompletedRightNonvanishing
import Langlands.Global.Factors.CuspidalPairCompletedEquationTransfer

/-! # The completed pair factors in the quotient estimate -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open Filter NumberField Set
open scoped Topology

universe u uQ

namespace Langlands.Global.GeneralLinearResidual

open Langlands.ComplexAnalysis CuspidalPairPoles
open Automorphic (CuspidalOperatorRealization CuspidalSpectralPresentation)
open CuspidalPairFunctionalEquation LocalFactor.Archimedean

open private norm_archimedeanPairEpsilonProduct_eq norm_finiteEpsilon_eq from
  Langlands.Global.Factors.CuspidalPairLeftLineBounds

/-- The completed normalization has a representative of exponential growth
on every strip from the imaginary axis to a fixed right boundary. -/
def HasRightStripNormalizedGrowth (M Λ E : ℂ → ℂ) : Prop :=
  ∃ N : ℂ → ℂ, (fun z => M z / rankOneNormalizingScalar Λ E z) =ᶠ[codiscrete ℂ] N ∧
    HasRightStripExponentialGrowth N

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

/-- The modulus of the completed epsilon factor depends only on the real part. -/
theorem norm_completedPairEpsilonProduct_eq {z w : ℂ} (hz : z.re = w.re) :
    ‖completedPairEpsilonProduct e S dR dR' dC dC' aR aC z‖ =
      ‖completedPairEpsilonProduct e S dR dR' dC dC' aR aC w‖ := by
  simp only [completedPairEpsilonProduct, norm_mul, norm_prod,
    norm_archimedeanPairEpsilonProduct_eq dR dR' dC dC' aR aC hz]
  rw [Finset.prod_congr rfl (fun v _ => norm_finiteEpsilon_eq e v hz)]

/-- In fact the epsilon factor is bounded on each closed vertical strip. -/
theorem hasStripExponentialGrowth_completedPairEpsilonProduct :
    HasStripExponentialGrowth (completedPairEpsilonProduct e S dR dR' dC dC' aR aC) := by
  intro a b
  let E := completedPairEpsilonProduct e S dR dR' dC dC' aR aC
  have hc : Continuous E := continuous_iff_continuousAt.mpr fun z =>
    (analyticAt_and_ne_zero_completedPairEpsilonProduct e S dR dR' dC dC' aR aC z).1.continuousAt
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b) |>.image
    (hc.norm.comp Complex.continuous_ofReal)).bddAbove
  refine ⟨max C 0, 0, 0, le_max_right _ _, le_rfl, fun z ha hb _ => ?_⟩
  rw [zero_mul, Real.exp_zero, mul_one, norm_completedPairEpsilonProduct_eq e S dR dR' dC dC' aR aC
    (w := (z.re : ℂ)) (Complex.ofReal_re _).symm]
  exact (hC (mem_image_of_mem _ (show z.re ∈ Icc a b from ⟨ha, hb⟩))).trans (le_max_left _ _)

/-- The completed pair and its epsilon factor supply the scalar hypotheses
of the quotient bound for the normalized coefficient. -/
theorem hasRightQuotientGrowth_of_completedPair
    (hT : IsTrivialOnSplitCentre T) (hT' : IsTrivialOnSplitCentre T')
    (bR bR' : {v : InfinitePlace F // v.IsReal} → List RealBlock)
    (bC bC' : {v : InfinitePlace F // v.IsComplex} → List ComplexCharacterData)
    {Λ M : ℂ → ℂ} {cond : Prop}
    (hc : (FinitePairLChoice.ofFactorChoice e).IsCompletedLFunction
      (archimedeanPairProduct bR bR' bC bC') Λ)
    (hp : HasSimplePoleProfile Λ cond) (hb : IsBoundedInVerticalStrips Λ)
    (hn : HasRightStripNormalizedGrowth M Λ (completedPairEpsilonProduct e S dR dR' dC dC' aR aC)) :
    HasRightQuotientGrowth M := by
  have h₂ := (completedPair_analyticAt_and_ne_zero_of_one_lt_re hT hT'
    (FinitePairLChoice.ofFactorChoice e) bR bR' bC bC' hp hc (s := 2) (by norm_num)).2
  obtain ⟨N, heq, hN⟩ := hn
  exact hasRightQuotientGrowth_of_rankOne hp hb h₂
    (analyticAt_and_ne_zero_completedPairEpsilonProduct e S dR dR' dC dC' aR aC)
    (hasStripExponentialGrowth_completedPairEpsilonProduct e S dR dR' dC dC' aR aC) heq hN

end Langlands.Global.GeneralLinearResidual
