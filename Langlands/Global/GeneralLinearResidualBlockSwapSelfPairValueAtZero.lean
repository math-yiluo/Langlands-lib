import Langlands.Global.GeneralLinearResidualBlockSwapStandardArchimedeanEpsilon
import Langlands.Global.GeneralLinearResidualBlockSwapStandardCompletedNormalization
import Langlands.Global.GeneralLinearResidualBlockSwapRegularValue
import Langlands.Global.Factors.CuspidalPairCompletedEquationTransfer
import Langlands.Global.Factors.CuspidalPairPoleProfileMeromorphy
import Langlands.Global.Factors.CuspidalPairPoleProof
import Langlands.Global.Factors.CuspidalPairGlobalFunctionalEquationProof
import Langlands.Automorphic.ContragredientSymmetry

/-! # The block-swap integral at zero for a contragredient pair

For a cuspidal realization `T` and a realization `T'` of the same rank with `T` contragredient
to `T'`, the completed functional equation gives the value of the block-swap integral at `0`
as the negative of its completed normalization. See the paired Markdown.
-/

noncomputable section

universe u

open scoped Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.CuspidalPairEisenstein

open Filter Set NumberField Langlands.Automorphic Langlands.Archimedean
open LocalFactor.Archimedean
open Langlands.Global.CuspidalPairFunctionalEquation (FinitePairFactorChoice
  HasIrreducibleAdmissibleComponents)
open Langlands.Global.CuspidalPairPoles (completedPairEpsilonProduct FinitePairLChoice
  archimedeanPairProduct archimedeanPairEpsilonProduct IsTrivialOnSplitCentre cuspidalPairPole
  rankOneNormalizingScalar_at_zero_of_swappedCompletedEquation
  analyticAt_and_ne_zero_completedPairEpsilonProduct)
open Langlands.Global.GeneralLinearResidual (rankOneNormalizingScalar
  blockSwap_normalForms_at_regularScalar)
open Langlands.NormalizedIntertwining Langlands.NormalizedIntertwining.Archimedean
open FunctionalEquationComparison (MeromorphicEq)

variable {F : Type u} [Field F] [NumberField F] {r t : ℕ}

local notation "RP" => {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsReal v}
local notation "CP" =>
  {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsComplex v}

/-- `f` has the regular value `w` at `z₀`: the normal form of `f` on `ℂ` is analytic at `z₀`, with
value `w` there. For a meromorphic `f` this says that `f` has a removable singularity at `z₀`
and extends there by `w`. -/
def HasRegularValueAt (f : ℂ → ℂ) (z₀ w : ℂ) : Prop :=
  AnalyticAt ℂ (toMeromorphicNFOn f univ) z₀ ∧ toMeromorphicNFOn f univ z₀ = w

/-- The rank-one normalizing scalar depends only on the meromorphic germs of `Λ`. -/
theorem rankOneNormalizingScalar_congr {Λ Λ₀ E : ℂ → ℂ} (hΛ : Meromorphic Λ)
    (hΛ₀ : Meromorphic Λ₀) (hE : Meromorphic E) (hEq : MeromorphicEq Λ Λ₀) :
    rankOneNormalizingScalar Λ E = rankOneNormalizingScalar Λ₀ E := by
  have hm : ∀ {L : ℂ → ℂ}, Meromorphic L → Meromorphic (fun s => L s / (L (s + 1) * E s)) :=
    fun {L} hL => hL.fun_div
      ((Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hL).fun_mul hE)
  funext z
  have ht : Tendsto (fun s : ℂ => s + 1) (𝓝[≠] z) (𝓝[≠] (z + 1)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact ((continuous_id.add continuous_const).tendsto z).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact fun h => hs (add_right_cancel h)
  have hloc : (fun s => Λ s / (Λ (s + 1) * E s)) =ᶠ[𝓝[≠] z]
      fun s => Λ₀ s / (Λ₀ (s + 1) * E s) := by
    filter_upwards [hEq z, ht.eventually (hEq (z + 1))] with s h0 h1
    rw [h0, h1]
  exact ((toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds (meromorphicOn_univ.mpr (hm hΛ))
    (mem_univ z)).trans ((toMeromorphicNFAt_eventuallyEq_nhds_congr hloc).trans
      (toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds (meromorphicOn_univ.mpr (hm hΛ₀))
        (mem_univ z)).symm)).eq_of_nhds

variable [CompactSpace (AdeleQuotient F)]

/-- **Value at zero for a contragredient pair.** Let `T`, `T'` be cuspidal realizations of
`GL_(r+1)` trivial on the split centre, with `T` contragredient to `T'`, and let `e` be a finite
factor choice for the pair `(D, P₂)` whose dual pair is `(P₂, D)`. Assume the completed
functional equation of `e` on `S` for the place parameters `bR`, `bC` of `T` and `esR`, `esC` of
`T'`, relating the pair to the swapped pair. Let `Λ` be a meromorphic completed L-function of the
pair, `E` the completed epsilon product, and `M` meromorphic such that `M / r` (with
`r = Λ(s) / (Λ(s + 1) E(s))`) agrees near `0`, off `0`, with a function analytic at `0`. Then `M`
has at `0` the regular value `-N(0)`, where `N` is the normal form of `M / r`. -/
theorem blockSwap_hasRegularValueAt_zero_of_selfPair {T T' : CuspidalOperatorRealization F r}
    (hsT : IsTrivialOnSplitCentre T) (hsT' : IsTrivialOnSplitCentre T')
    (hcontra : OperatorRealization.IsContragredientOf T.realization T'.realization)
    {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles F)}
    {D : CuspidalSpectralPresentation.{u, u} T} {P₂ : CuspidalSpectralPresentation.{u, u} T'}
    {h : HasIrreducibleAdmissibleComponents D} {h₂ : HasIrreducibleAdmissibleComponents P₂}
    (e : FinitePairFactorChoice ψ D P₂ P₂ D h h₂ h₂ h) (S : Finset (FinitePlace F))
    {bR esR : RP → List RealBlock} {bC esC : CP → List ComplexCharacterData}
    (hbR : ∀ v, T.realization.HasRealPlaceParameter v (bR v))
    (hesR : ∀ v, T'.realization.HasRealPlaceParameter v (esR v))
    (hbC : ∀ v, T.realization.HasComplexPlaceParameter v (bC v))
    (hesC : ∀ v, T'.realization.HasComplexPlaceParameter v (esC v))
    (aR : RP → ℝˣ) (aC : CP → ℂˣ)
    (hFE : e.CompletedEquationHolds S (archimedeanPairProduct bR esR bC esC)
      (archimedeanPairProduct esR bR esC bC) (archimedeanPairEpsilonProduct bR esR bC esC aR aC))
    {Λ M : ℂ → ℂ} (hΛm : Meromorphic Λ)
    (hΛ : (FinitePairLChoice.ofFactorChoice e).IsCompletedLFunction
      (archimedeanPairProduct bR esR bC esC) Λ)
    (hM : Meromorphic M)
    (hG : ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧
      blockSwapCompletedNormalizedValue M Λ (completedPairEpsilonProduct e S bR esR bC esC aR aC)
        =ᶠ[𝓝[≠] 0] G) :
    HasRegularValueAt M 0 (-toMeromorphicNFOn (blockSwapCompletedNormalizedValue M Λ
      (completedPairEpsilonProduct e S bR esR bC esC aR aC)) univ 0) := by
  set E := completedPairEpsilonProduct e S bR esR bC esC aR aC with hE_def
  obtain ⟨-, hΛexists⟩ := cuspidalPairPole.{u, u} F r r T T' hsT hsT' D P₂ h h₂
  obtain ⟨Λ₀, hΛ₀c, hprof, -⟩ := hΛexists (FinitePairLChoice.ofFactorChoice e) bR esR hbR hesR
    bC esC hbC hesC
  have hcond : ∃ hrt : r = r, OperatorRealization.IsContragredientOf (n := r + 1)
      (hrt ▸ T.realization) T'.realization := ⟨rfl, hcontra⟩
  obtain ⟨hR, hR0⟩ := rankOneNormalizingScalar_at_zero_of_swappedCompletedEquation
    (FinitePairLChoice.ofFactorChoice e) e S bR esR bC esC aR aC hprof.meromorphic hΛ₀c hprof
    hcond hFE
  have hΛΛ₀ : MeromorphicEq Λ Λ₀ := by
    obtain ⟨σ₁, hσ₁⟩ := hΛ
    obtain ⟨σ₂, hσ₂⟩ := hΛ₀c
    refine FunctionalEquationComparison.eq_on_halfplane_meromorphicEq (σ := max σ₁ σ₂) hΛm
      hprof.meromorphic fun s hs => ?_
    obtain ⟨-, a, ha, heqa⟩ := hσ₁ s ((le_max_left _ _).trans_lt hs)
    obtain ⟨-, b, hb, heqb⟩ := hσ₂ s ((le_max_right _ _).trans_lt hs)
    rw [heqa, heqb, ha.unique hb]
    rfl
  have hEm : Meromorphic E := fun s =>
    (analyticAt_and_ne_zero_completedPairEpsilonProduct e S bR esR bC esC aR aC s).1.meromorphicAt
  have hscal : rankOneNormalizingScalar Λ E = rankOneNormalizingScalar Λ₀ E :=
    rankOneNormalizingScalar_congr hΛm hprof.meromorphic hEm hΛΛ₀
  obtain ⟨G, hGa, hGeq⟩ := hG
  have key := blockSwap_normalForms_at_regularScalar hM hGa
    ⟨hscal ▸ hR, by rw [hscal, hR0]; exact neg_ne_zero.mpr one_ne_zero⟩ hGeq
  refine ⟨key.2.1, ?_⟩
  have hN : toMeromorphicNFOn (blockSwapCompletedNormalizedValue M Λ E) univ 0 = G 0 := key.1.2
  rw [key.2.2, hN, hscal, hR0, neg_one_mul]

/-- **Value at zero of the standard completed normalization.** Under the hypotheses of
`blockSwap_hasRegularValueAt_zero_of_selfPair`, let the place parameters `bR`, `bC` of `T`,
`bR'`, `bC'` of `dualRealization T'`, `esR`, `esC` of `T'` and Langlands parameters `dR`, `dC` of
the standard pair blocks be as in `exists_standardBlockSwapArchimedeanData`. If the standard
completed normalization `standardBlockSwapCompletedNormalizedValue e S dR dC aR aC M Λ` agrees near
`0`, off `0`, with a function analytic at `0`, then `M` has at `0` the regular value
`-N(0)`, where `N` is the normal form of that completed normalization. -/
theorem standardBlockSwap_hasRegularValueAt_zero_of_selfPair
    {T T' : CuspidalOperatorRealization F r}
    (hsT : IsTrivialOnSplitCentre T) (hsT' : IsTrivialOnSplitCentre T')
    (hcontra : OperatorRealization.IsContragredientOf T.realization T'.realization)
    {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles F)}
    {D : CuspidalSpectralPresentation.{u, u} T} {P₂ : CuspidalSpectralPresentation.{u, u} T'}
    {h : HasIrreducibleAdmissibleComponents D} {h₂ : HasIrreducibleAdmissibleComponents P₂}
    (e : FinitePairFactorChoice ψ D P₂ P₂ D h h₂ h₂ h) (S : Finset (FinitePlace F))
    {bR bR' : RP → List RealBlock} {bC bC' : CP → List ComplexCharacterData}
    {hbC : ∀ v, (bC v).length = r + 1} {hbC' : ∀ v, (bC' v).length = r + 1}
    {esR : RP → List RealBlock} {esC : CP → List ComplexCharacterData}
    {dR : RP → Fin 2 → List RealBlock} {dC : CP → Fin 2 → List ComplexCharacterData}
    (hparR : ∀ v, T.realization.HasRealPlaceParameter v (bR v) ∧
      (dualRealization T').realization.HasRealPlaceParameter v (bR' v) ∧
      T'.realization.HasRealPlaceParameter v (esR v))
    (hparC : ∀ v, T.realization.HasComplexPlaceParameter v (bC v) ∧
      (dualRealization T').realization.HasComplexPlaceParameter v (bC' v) ∧
      T'.realization.HasComplexPlaceParameter v (esC v))
    (hps : ∀ i, IsBlockParameters (standardPlaceSystem i)
      (standardPairBlocks bR bR' bC bC' hbC hbC' i) (standardPlaceParams dR dC i))
    (aR : RP → ℝˣ) (aC : CP → ℂˣ)
    (hFE : e.CompletedEquationHolds S (archimedeanPairProduct bR esR bC esC)
      (archimedeanPairProduct esR bR esC bC) (archimedeanPairEpsilonProduct bR esR bC esC aR aC))
    {Λ M : ℂ → ℂ} (hΛm : Meromorphic Λ)
    (hΛ : (FinitePairLChoice.ofFactorChoice e).IsCompletedLFunction
      (archimedeanPairProduct bR esR bC esC) Λ)
    (hM : Meromorphic M)
    (hG : ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧
      standardBlockSwapCompletedNormalizedValue e S dR dC aR aC M Λ =ᶠ[𝓝[≠] 0] G) :
    HasRegularValueAt M 0
      (-toMeromorphicNFOn (standardBlockSwapCompletedNormalizedValue e S dR dC aR aC M Λ) univ 0) := by
  have hE := completedPairEpsilonProduct_blockSwap_eq T T' hparR hparC hps e S aR aC
  unfold standardBlockSwapCompletedNormalizedValue at hG ⊢
  rw [hE] at hG ⊢
  exact blockSwap_hasRegularValueAt_zero_of_selfPair hsT hsT' hcontra e S
    (fun v => (hparR v).1) (fun v => (hparR v).2.2) (fun v => (hparC v).1)
    (fun v => (hparC v).2.2) aR aC hFE hΛm hΛ hM hG

open HeckeFunctionalEquation (IsRealAdditiveComponent IsComplexAdditiveComponent) in
/-- **Value at zero with the global functional equation.** Let `ψ` be a nontrivial additive
character of the adeles trivial on `F`, and let `T`, `T'` be cuspidal realizations of `GL_(r+1)`,
trivial on the split centre, with `T` contragredient to `T'`, with spectral presentations `D`,
`P₂`. There is a finite set `S` of finite places containing the exceptional sets of `D` and `P₂`
such that the conclusion of `blockSwap_hasRegularValueAt_zero_of_selfPair` holds for every finite
factor choice `e` for `(D, P₂)` with dual pair `(P₂, D)`, the archimedean components `aR`, `aC`
of `ψ` and all place parameters, without a functional equation hypothesis. -/
theorem blockSwap_hasRegularValueAt_zero_of_selfPair_of_globalEquation
    {T T' : CuspidalOperatorRealization F r}
    (hsT : IsTrivialOnSplitCentre T) (hsT' : IsTrivialOnSplitCentre T')
    (hcontra : OperatorRealization.IsContragredientOf T.realization T'.realization)
    {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles F)} (hψ : ∃ x : Adeles F, ψ x ≠ 1)
    (hψF : ∀ x : F, ψ (diagonal F x) = 1)
    (D : CuspidalSpectralPresentation.{u, u} T) (P₂ : CuspidalSpectralPresentation.{u, u} T')
    (h : HasIrreducibleAdmissibleComponents D) (h₂ : HasIrreducibleAdmissibleComponents P₂) :
    ∃ S : Finset (FinitePlace F), D.exceptional ⊆ S ∧ P₂.exceptional ⊆ S ∧
      ∀ (e : FinitePairFactorChoice ψ D P₂ P₂ D h h₂ h₂ h) (aR : RP → ℝˣ),
        (∀ v, IsRealAdditiveComponent ψ v.1 v.2 (aR v)) →
      ∀ (aC : CP → ℂˣ), (∀ v, IsComplexAdditiveComponent ψ v.1 v.2 (aC v)) →
      ∀ {bR esR : RP → List RealBlock} {bC esC : CP → List ComplexCharacterData},
        (∀ v, T.realization.HasRealPlaceParameter v (bR v)) →
        (∀ v, T'.realization.HasRealPlaceParameter v (esR v)) →
        (∀ v, T.realization.HasComplexPlaceParameter v (bC v)) →
        (∀ v, T'.realization.HasComplexPlaceParameter v (esC v)) →
      ∀ {Λ M : ℂ → ℂ}, Meromorphic Λ →
        (FinitePairLChoice.ofFactorChoice e).IsCompletedLFunction
          (archimedeanPairProduct bR esR bC esC) Λ →
        Meromorphic M →
        (∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ blockSwapCompletedNormalizedValue M Λ
          (completedPairEpsilonProduct e S bR esR bC esC aR aC) =ᶠ[𝓝[≠] 0] G) →
        HasRegularValueAt M 0 (-toMeromorphicNFOn (blockSwapCompletedNormalizedValue M Λ
          (completedPairEpsilonProduct e S bR esR bC esC aR aC)) univ 0) := by
  have hsymm : T'.realization.IsContragredientOf T.realization :=
    CuspidalOperatorRealization.isContragredientOf_symm hcontra
  obtain ⟨-, S, hDS, hPS, -, -, -, hall⟩ := cuspidalPairGlobalFunctionalEquation.{u, u} F ψ hψ hψF
    r r T T' T' T hsymm hcontra D P₂ P₂ D h h₂ h₂ h
  refine ⟨S, hDS, hPS, fun e aR haR aC haC bR esR bC esC hbR hesR hbC hesC Λ M hΛm hΛ hM hG =>
    ?_⟩
  have hFE := (hall e).2 aR haR aC haC bR esR esR bR hbR hesR hesR hbR bC esC esC bC hbC hesC
    hesC hbC
  exact blockSwap_hasRegularValueAt_zero_of_selfPair hsT hsT' hcontra e S hbR hesR hbC hesC aR aC
    hFE hΛm hΛ hM hG

end Langlands.Global.CuspidalPairEisenstein
