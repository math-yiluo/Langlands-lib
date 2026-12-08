import Langlands.Global.GeneralLinearResidualBlockSwapPartialNormalization
import Langlands.Global.GeneralLinearResidualRankOneSign
import Langlands.Global.Factors.CuspidalPairCompletedRightNonvanishing

/-! # Comparison of partial and completed block-swap normalization -/

noncomputable section

open NumberField Set Filter
open scoped Topology

set_option autoImplicit false

universe u uQ

namespace Langlands.Global.GeneralLinearResidual

open Automorphic (CuspidalOperatorRealization CuspidalSpectralPresentation)
open CuspidalPairBoundaryNonvanishing (IsPartialPairLFunction)
open FunctionalEquationComparison (MeromorphicEq NonzeroMeromorphic)
open CuspidalPairPoles CuspidalPairPartialContinuation LocalFactor.Archimedean
open CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)

/-- The normalizing scalar contributed by the omitted places, given the product `D`
of their reciprocal local L-factors and the epsilon factor `E`. -/
def blockSwapOmittedScalar (D E : ℂ → ℂ) (z : ℂ) : ℂ :=
  D (z + 1) / (D z * E z)

private theorem add_one_tendsto_nhdsNE (z : ℂ) :
    Tendsto (fun s : ℂ => s + 1) (𝓝[≠] z) (𝓝[≠] (z + 1)) := by
  apply tendsto_inf.2
  constructor
  · exact (continuous_id.add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · apply tendsto_principal.mpr
    filter_upwards [self_mem_nhdsWithin] with s hs
    simpa only [mem_compl_iff, mem_singleton_iff, add_left_inj] using hs

private theorem meromorphic_rankOneRatio {Λ E : ℂ → ℂ} (hΛ : Meromorphic Λ)
    (hE : Meromorphic E) : Meromorphic (fun z => Λ z / (Λ (z + 1) * E z)) :=
  hΛ.fun_div ((Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hΛ).fun_mul hE)

/-- The completed pair scalar is the product of the partial pair ratio and the scalar
for the omitted places, as meromorphic germs. -/
theorem rankOneNormalizingScalar_meromorphicEq_omitted_mul
    {Λ L D E : ℂ → ℂ} (hΛ : Meromorphic Λ) (hD : NonzeroMeromorphic D) (hE : Meromorphic E)
    (hpartial : MeromorphicEq (fun z => D z * Λ z) L) :
    MeromorphicEq (rankOneNormalizingScalar Λ E)
      (fun z => (L z / L (z + 1)) * blockSwapOmittedScalar D E z) := by
  intro z
  have hr : MeromorphicOn (fun s => Λ s / (Λ (s + 1) * E s)) univ :=
    (meromorphic_rankOneRatio hΛ hE).meromorphicOn
  have hreg := hr.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z)
  have hD₁ := (add_one_tendsto_nhdsNE z).eventually (hD.eventually_ne_zero (z + 1))
  have hL₁ := (hpartial (z + 1)).comp_tendsto (add_one_tendsto_nhdsNE z)
  filter_upwards [hreg, hpartial z, hL₁, hD.eventually_ne_zero z, hD₁]
    with s hNF hL₀ hL₁ hD₀ hD₁
  change D (s + 1) * Λ (s + 1) = L (s + 1) at hL₁
  change D (s + 1) ≠ 0 at hD₁
  change rankOneNormalizingScalar Λ E s = Λ s / (Λ (s + 1) * E s) at hNF
  rw [hNF, ← hL₀, ← hL₁, blockSwapOmittedScalar]
  simp only [div_eq_mul_inv, mul_inv_rev]
  symm
  calc
    _ = (D s * (D s)⁻¹) * ((D (s + 1))⁻¹ * D (s + 1)) *
          (Λ s * ((E s)⁻¹ * (Λ (s + 1))⁻¹)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hD₀, inv_mul_cancel₀ hD₁, one_mul, one_mul]

variable {F : Type u} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
  {r t : ℕ} {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
  {P : CuspidalSpectralPresentation.{u, uQ} T} {P' : CuspidalSpectralPresentation.{u, uQ} T'}
  {S : Finset (FinitePlace F)} {hP : P.exceptional ⊆ S} {hP' : P'.exceptional ⊆ S}

/-- For the actual completed pair, the omitted scalar uses the product of the
finite and archimedean denominators in the completion. -/
theorem rankOneNormalizingScalar_meromorphicEq_of_completedPair
    {h : HasIrreducibleAdmissibleComponents P} {h' : HasIrreducibleAdmissibleComponents P'}
    (c : FinitePairLChoice P P' h h')
    (dR dR' : {v : InfinitePlace F // v.IsReal} → List RealBlock)
    (dC dC' : {v : InfinitePlace F // v.IsComplex} → List ComplexCharacterData)
    {Λ L E : ℂ → ℂ} (hΛ : Meromorphic Λ) (hE : Meromorphic E)
    (hc : c.IsCompletedLFunction (archimedeanPairProduct dR dR' dC dC') Λ)
    (hL : IsPartialPairLFunction P P' hP hP' L) :
    MeromorphicEq (rankOneNormalizingScalar Λ E)
      (fun z => (L z / L (z + 1)) *
        blockSwapOmittedScalar (omittedPairDenominator c S dR dR' dC dC') E z) := by
  let D := omittedPairDenominator c S dR dR' dC dC'
  have hDL : MeromorphicEq (fun s => D s * Λ s) L :=
    omittedPairDenominator_mul_meromorphicEq_partial c S hP hP' dR dR' dC dC' hΛ hc hL
  have hLm := meromorphicOn_univ.mp hL.1
  obtain ⟨σ, hσ⟩ := exists_partialBlockSwapScalar_eq_div hL
  let z₀ : ℂ := (σ : ℂ) + 1
  have hz₀ : σ < z₀.re := by simp [z₀]
  have hnear : ∀ᶠ z in 𝓝 z₀, σ < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz₀
  have hL₀ : meromorphicOrderAt L z₀ ≠ ⊤ := by
    apply (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hLm z₀)).mpr
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds] with z hz
    exact (hσ z hz).2.1
  have hLu : NonzeroMeromorphic L :=
    ⟨hLm, fun z => hL.1.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (mem_univ z₀) (mem_univ z) hL₀⟩
  have hD : NonzeroMeromorphic D := by
    refine FunctionalEquationComparison.nonzeroMeromorphic_of_eventually
      (fun z => (analyticAt_omittedPairDenominator c S dR dR' dC dC' z).meromorphicAt) ?_
    intro z
    filter_upwards [hDL z, hLu.eventually_ne_zero z] with s hEq hs
    exact fun h0 => hs (by rw [← hEq, h0, zero_mul])
  exact rankOneNormalizingScalar_meromorphicEq_omitted_mul hΛ hD hE hDL

/-- If the restricted evaluation is the omitted scalar times the local normalized
evaluation, the completed normalization of the ordinary evaluation agrees with that local
evaluation as meromorphic germs. -/
theorem blockSwapCompletedNormalization_meromorphicEq
    {Λ L D E M R N : ℂ → ℂ}
    (hL : IsPartialPairLFunction P P' hP hP' L)
    (hΛ : Meromorphic Λ) (hD : NonzeroMeromorphic D) (hE : NonzeroMeromorphic E)
    (hMm : Meromorphic M) (hRm : Meromorphic R)
    (hpartial : MeromorphicEq (fun z => D z * Λ z) L)
    {σ : ℝ} (hM : ∀ z : ℂ, σ < z.re → M z = partialBlockSwapScalar P P' hP hP' z * R z)
    (hR : MeromorphicEq R (fun z => blockSwapOmittedScalar D E z * N z)) :
    MeromorphicEq (fun z => M z / rankOneNormalizingScalar Λ E z) N := by
  have hscalar := rankOneNormalizingScalar_meromorphicEq_omitted_mul hΛ hD hE.1 hpartial
  have hpart := partialNormalizedBlockSwapValue_meromorphicEq hL hMm hRm hM
  intro z
  have hD₁ := (add_one_tendsto_nhdsNE z).eventually (hD.eventually_ne_zero (z + 1))
  filter_upwards [hscalar z, hpart z, hR z, hD.eventually_ne_zero z,
    hD₁, hE.eventually_ne_zero z] with s hs hps hRs hD₀ hD₁ hEs
  change D (s + 1) ≠ 0 at hD₁
  have hne : blockSwapOmittedScalar D E s ≠ 0 := div_ne_zero hD₁ (mul_ne_zero hD₀ hEs)
  calc
    M s / rankOneNormalizingScalar Λ E s =
        partialNormalizedBlockSwapValue L M s / blockSwapOmittedScalar D E s := by
      rw [hs, partialNormalizedBlockSwapValue, div_div]
    _ = N s := by rw [hps, hRs, mul_div_cancel_left₀ _ hne]

end Langlands.Global.GeneralLinearResidual
