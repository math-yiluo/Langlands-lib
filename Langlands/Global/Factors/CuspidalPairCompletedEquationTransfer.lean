import Langlands.Analysis.Meromorphic.RootHyperplanePoles
import Langlands.Global.Factors.CuspidalPairLeftLineBounds
import Langlands.Global.Factors.CuspidalPairPoleSymmetry
import Langlands.Global.Factors.FiniteComparisonProof
import Langlands.Global.GeneralLinearResidualRankOneSign
import Langlands.Representation.RankinSelberg.BoundaryRationalRegularity

/-! # The completed functional equation for independently chosen continuations -/

noncomputable section

open Filter NumberField Set
open scoped NNReal Topology

set_option autoImplicit false

universe u uQ

namespace Langlands.Global.CuspidalPairPoles

open Automorphic (CuspidalOperatorRealization CuspidalSpectralPresentation)
open CuspidalPairFunctionalEquation CuspidalPairEulerConvergence LocalFactor.Archimedean
open CuspidalPairFunctionalEquation.FinitePairFactorChoice (one_lt_residueCardinality)

variable {F : Type u} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
  {r t : ℕ} {T Td : CuspidalOperatorRealization F r} {T' Td' : CuspidalOperatorRealization F t}
  {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles F)}
  {P : CuspidalSpectralPresentation.{u, uQ} T} {P' : CuspidalSpectralPresentation.{u, uQ} T'}
  {Pd : CuspidalSpectralPresentation.{u, uQ} Td} {Pd' : CuspidalSpectralPresentation.{u, uQ} Td'}
  {h : HasIrreducibleAdmissibleComponents P} {h' : HasIrreducibleAdmissibleComponents P'}
  {hd : HasIrreducibleAdmissibleComponents Pd} {hd' : HasIrreducibleAdmissibleComponents Pd'}

/-- The finite epsilon product on the exceptional set times the archimedean
epsilon product. -/
def completedPairEpsilonProduct (e : FinitePairFactorChoice ψ P P' Pd Pd' h h' hd hd')
    (S : Finset (FinitePlace F))
    (dR dR' : {v : InfinitePlace F // v.IsReal} → List RealBlock)
    (dC dC' : {v : InfinitePlace F // v.IsComplex} → List ComplexCharacterData)
    (aR : {v : InfinitePlace F // v.IsReal} → ℝˣ)
    (aC : {v : InfinitePlace F // v.IsComplex} → ℂˣ) (s : ℂ) : ℂ :=
  (∏ v ∈ S, e.finiteEpsilon v s) * archimedeanPairEpsilonProduct dR dR' dC dC' aR aC s

/-- The completed epsilon product is a holomorphic unit at every point. -/
theorem analyticAt_and_ne_zero_completedPairEpsilonProduct
    (e : FinitePairFactorChoice ψ P P' Pd Pd' h h' hd hd') (S : Finset (FinitePlace F))
    (dR dR' : {v : InfinitePlace F // v.IsReal} → List RealBlock)
    (dC dC' : {v : InfinitePlace F // v.IsComplex} → List ComplexCharacterData)
    (aR : {v : InfinitePlace F // v.IsReal} → ℝˣ)
    (aC : {v : InfinitePlace F // v.IsComplex} → ℂˣ) (s : ℂ) :
    AnalyticAt ℂ (completedPairEpsilonProduct e S dR dR' dC dC' aR aC) s ∧
      completedPairEpsilonProduct e S dR dR' dC dC' aR aC s ≠ 0 := by
  classical
  have hpt (v : FinitePlace F) : Differentiable ℂ (RankinSelberg.spectralPoint (residueCardinality v)) :=
    RankinSelberg.UnitaryGeneric.differentiable_spectralPoint' (one_lt_residueCardinality v)
  have hpt0 (v : FinitePlace F) (z : ℂ) : RankinSelberg.spectralPoint (residueCardinality v) z ≠ 0 :=
    RankinSelberg.spectralPoint_ne_zero_of_pos (zero_lt_one.trans (one_lt_residueCardinality v)) z
  have hfin (v : FinitePlace F) : Differentiable ℂ (e.finiteEpsilon v) := by
    intro z
    unfold FinitePairFactorChoice.finiteEpsilon
    exact ((hpt v z).zpow (.inl (hpt0 v z))).const_mul _
  have hdiff : Differentiable ℂ (completedPairEpsilonProduct e S dR dR' dC dC' aR aC) := by
    unfold completedPairEpsilonProduct archimedeanPairEpsilonProduct
    refine (Langlands.Analysis.Meromorphic.differentiable_finsetProd_apply S (fun v _ => hfin v)).mul
      ((Langlands.Analysis.Meromorphic.differentiable_finsetProd_apply Finset.univ ?_).mul
        (Langlands.Analysis.Meromorphic.differentiable_finsetProd_apply Finset.univ ?_))
    · intro v _
      exact differentiable_realEpsilon (realPairBlocks (dR v) (dR' v)) (aR v)
        (NNReal.sqrt ‖(aR v : ℝ)‖₊) (NNReal.sqrt_pos.mpr (nnnorm_pos.mpr (aR v).ne_zero))
    · intro v _
      exact differentiable_complexEpsilon (complexPairBlocks (dC v) (dC' v)) (aC v)
        ‖(aC v : ℂ)‖₊ (nnnorm_pos.mpr (aC v).ne_zero)
  refine ⟨hdiff.analyticAt s, ?_⟩
  unfold completedPairEpsilonProduct archimedeanPairEpsilonProduct
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun v _ =>
    mul_ne_zero (e.epsilon v).1.ne_zero (zpow_ne_zero _ (hpt0 v s)))
    (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => Units.ne_zero _)
      (Finset.prod_ne_zero_iff.mpr fun _ _ => Units.ne_zero _))

private theorem completedPair_meromorphicEq {Λ L Linf : ℂ → ℂ}
    (c e : FinitePairLChoice P P' h h') (hΛm : Meromorphic Λ) (hLm : Meromorphic L)
    (hΛ : c.IsCompletedLFunction Linf Λ) (hL : e.IsCompletedLFunction Linf L) :
    FunctionalEquationComparison.MeromorphicEq Λ L := by
  obtain ⟨σ, hσ⟩ := hΛ
  obtain ⟨τ, hτ⟩ := hL
  refine FunctionalEquationComparison.eq_on_halfplane_meromorphicEq (σ := max σ τ) hΛm hLm ?_
  intro z hz
  obtain ⟨_, a, ha, heqa⟩ := hσ z ((le_max_left _ _).trans_lt hz)
  obtain ⟨_, b, hb, heqb⟩ := hτ z ((le_max_right _ _).trans_lt hz)
  have hb' : HasProd (fun v => c.finiteL v z) b := hb.congr_fun
    (fun v => c.finiteL_eq_of_localClass_eq e v rfl rfl z)
  rw [heqa, heqb, ha.unique hb']

/-- Replacing the two continuations in a completed functional equation by
other certified continuations preserves that equation off a discrete set. -/
theorem completedEquation_of_certifiedChoices
    (c : FinitePairLChoice P P' h h') (cd : FinitePairLChoice Pd Pd' hd hd')
    (e : FinitePairFactorChoice ψ P P' Pd Pd' h h' hd hd') (S : Finset (FinitePlace F))
    (dR dR' dRd dRd' : {v : InfinitePlace F // v.IsReal} → List RealBlock)
    (dC dC' dCd dCd' : {v : InfinitePlace F // v.IsComplex} → List ComplexCharacterData)
    (aR : {v : InfinitePlace F // v.IsReal} → ℝˣ)
    (aC : {v : InfinitePlace F // v.IsComplex} → ℂˣ)
    {Λ D : ℂ → ℂ} (hΛm : Meromorphic Λ) (hDm : Meromorphic D)
    (hΛ : c.IsCompletedLFunction (archimedeanPairProduct dR dR' dC dC') Λ)
    (hD : cd.IsCompletedLFunction (archimedeanPairProduct dRd dRd' dCd dCd') D)
    (he : e.CompletedEquationHolds S (archimedeanPairProduct dR dR' dC dC')
      (archimedeanPairProduct dRd dRd' dCd dCd') (archimedeanPairEpsilonProduct dR dR' dC dC' aR aC)) :
    ∀ᶠ s in codiscrete ℂ, Λ s = completedPairEpsilonProduct e S dR dR' dC dC' aR aC s * D (1 - s) := by
  let ed : FinitePairLChoice Pd Pd' hd hd' :=
    ⟨e.additive, e.measure, e.measure_spec, e.dualLPolynomial, e.dualLPolynomial_spec⟩
  obtain ⟨σ, Λ₀, D₀, hΛ₀m, hD₀m, hprod, hEq⟩ := he
  have hΛ₀ : (FinitePairLChoice.ofFactorChoice e).IsCompletedLFunction
      (archimedeanPairProduct dR dR' dC dC') Λ₀ := by
    refine ⟨σ, fun s hs => ?_⟩
    obtain ⟨hsum, _, a, _, ha, _, heq, _⟩ := hprod s hs
    exact ⟨hsum, a, ha, heq⟩
  have hD₀ : ed.IsCompletedLFunction (archimedeanPairProduct dRd dRd' dCd dCd') D₀ := by
    refine ⟨σ, fun s hs => ?_⟩
    obtain ⟨_, hsum, _, b, _, hb, _, heq⟩ := hprod s hs
    exact ⟨hsum, b, hb, heq⟩
  have hleft := completedPair_meromorphicEq c _ hΛm (meromorphicOn_univ.mp hΛ₀m) hΛ hΛ₀
  have hright := completedPair_meromorphicEq cd ed hDm (meromorphicOn_univ.mp hD₀m) hD hD₀
  filter_upwards [eventuallyEq_codiscrete_iff_forall_eventuallyEq_nhdsNE.mpr hleft,
    eventuallyEq_codiscrete_iff_forall_eventuallyEq_nhdsNE.mpr hright.reflect, hEq]
    with s hlefts hrights heqs
  simpa only [completedPairEpsilonProduct, hlefts, hrights] using heqs

/-- For two cuspidal presentations of the same rank whose completed pair
equation relates the pair to the swapped pair, the completed scalar of the
interchange at equal parameters equals `-1`. -/
theorem rankOneNormalizingScalar_at_zero_of_swappedCompletedEquation
    {T₁ T₂ : CuspidalOperatorRealization F r}
    {P₁ : CuspidalSpectralPresentation.{u, uQ} T₁} {P₂ : CuspidalSpectralPresentation.{u, uQ} T₂}
    {h₁ : HasIrreducibleAdmissibleComponents P₁} {h₂ : HasIrreducibleAdmissibleComponents P₂}
    (c : FinitePairLChoice P₁ P₂ h₁ h₂)
    (e : FinitePairFactorChoice ψ P₁ P₂ P₂ P₁ h₁ h₂ h₂ h₁) (S : Finset (FinitePlace F))
    (dR dR' : {v : InfinitePlace F // v.IsReal} → List RealBlock)
    (dC dC' : {v : InfinitePlace F // v.IsComplex} → List ComplexCharacterData)
    (aR : {v : InfinitePlace F // v.IsReal} → ℝˣ)
    (aC : {v : InfinitePlace F // v.IsComplex} → ℂˣ)
    {Λ : ℂ → ℂ} {cond : Prop} (hΛm : Meromorphic Λ)
    (hΛ : c.IsCompletedLFunction (archimedeanPairProduct dR dR' dC dC') Λ)
    (hprofile : HasSimplePoleProfile Λ cond) (hpole : cond)
    (he : e.CompletedEquationHolds S (archimedeanPairProduct dR dR' dC dC')
      (archimedeanPairProduct dR' dR dC' dC) (archimedeanPairEpsilonProduct dR dR' dC dC' aR aC)) :
    let R := GeneralLinearResidual.rankOneNormalizingScalar Λ
      (completedPairEpsilonProduct e S dR dR' dC dC' aR aC)
    AnalyticAt ℂ R 0 ∧ R 0 = -1 := by
  have hΛ' : c.swap.IsCompletedLFunction (archimedeanPairProduct dR' dR dC' dC) Λ := by
    rw [archimedeanPairProduct_swap dR dR' dC dC']
    exact (c.isCompletedLFunction_swap _ _).mpr hΛ
  exact GeneralLinearResidual.rankOneNormalizingScalar_at_zero hprofile hpole
    (analyticAt_and_ne_zero_completedPairEpsilonProduct e S dR dR' dC dC' aR aC)
    (completedEquation_of_certifiedChoices c c.swap e S dR dR' dR' dR dC dC' dC' dC
      aR aC hΛm hΛm hΛ hΛ' he)

end Langlands.Global.CuspidalPairPoles
