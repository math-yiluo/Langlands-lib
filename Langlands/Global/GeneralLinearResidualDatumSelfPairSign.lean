import Langlands.Global.GeneralLinearResidualDatumPointExclusion
import Langlands.Global.GeneralLinearResidualBlockSwapSelfPairValueAtZero
import Langlands.Global.GeneralLinearResidualPairEstimates
import Langlands.Global.Factors.CuspidalPairPoleAdditiveInputs

/-! # The normalized limit at zero for a repeated cuspidal block -/
noncomputable section
open NumberField Set Filter Topology CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.GeneralLinearResidual
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
open Langlands.Archimedean LocalFactor.Archimedean
open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints GeneralLinearGroupPoints
open CuspidalPairEisenstein
open CuspidalPairPoles (IsTrivialOnSplitCentre completedPairEpsilonProduct FinitePairLChoice
  archimedeanPairProduct cuspidalPairPole rankOneNormalizingScalar_at_zero_of_swappedCompletedEquation
  analyticAt_and_ne_zero_completedPairEpsilonProduct)
open CuspidalPairFunctionalEquation (FinitePairFactorChoice HasIrreducibleAdmissibleComponents)
open HeckeFunctionalEquation (standardGlobalAdditiveCharacter standardGlobalAdditiveCharacter_diagonal
  standardGlobalAdditiveCharacter_isRealComponent standardGlobalAdditiveCharacter_isComplexComponent)
attribute [local instance] discreteHeckeGeneralLinearIsAffine discreteHeckeGeneralLinearLocallyOfFiniteType
variable {F : Type} [Field F] [NumberField F] {r : ℕ}
variable [CompactSpace (AdeleQuotient F)]
local notation "RP" => {v : InfinitePlace F // InfinitePlace.IsReal v}
local notation "CP" => {v : InfinitePlace F // InfinitePlace.IsComplex v}
local notation "χ" => standardGlobalAdditiveCharacter F

/-- The rank-one scalar of a cuspidal pair with swapped presentations
on the dual side and the standard global additive character. -/
def IsSelfPairScalar (T T' : CuspidalOperatorRealization F r) (R : ℂ → ℂ) : Prop :=
  ∃ (D : CuspidalSpectralPresentation.{0,0} T) (P : CuspidalSpectralPresentation.{0,0} T')
    (h : HasIrreducibleAdmissibleComponents D) (h' : HasIrreducibleAdmissibleComponents P)
    (e : FinitePairFactorChoice χ D P P D h h' h' h) (S : Finset (FinitePlace F))
    (bR esR : RP → List RealBlock) (bC esC : CP → List ComplexCharacterData) (Λ : ℂ → ℂ),
    e.IsUnramifiedOutside S ∧ (∀ v, T.realization.HasRealPlaceParameter v (bR v)) ∧
    (∀ v, T'.realization.HasRealPlaceParameter v (esR v)) ∧
    (∀ v, T.realization.HasComplexPlaceParameter v (bC v)) ∧
    (∀ v, T'.realization.HasComplexPlaceParameter v (esC v)) ∧ Meromorphic Λ ∧
    (FinitePairLChoice.ofFactorChoice e).IsCompletedLFunction
      (archimedeanPairProduct bR esR bC esC) Λ ∧
    R = rankOneNormalizingScalar Λ (completedPairEpsilonProduct e S bR esR bC esC 1 1)

variable {T T' : CuspidalOperatorRealization F r}

private theorem epsilon_eq {D : CuspidalSpectralPresentation.{0,0} T}
    {P : CuspidalSpectralPresentation.{0,0} T'}
    {h : HasIrreducibleAdmissibleComponents D} {h' : HasIrreducibleAdmissibleComponents P}
    {e : FinitePairFactorChoice χ D P P D h h' h' h} {S S' : Finset (FinitePlace F)}
    (hs : e.IsUnramifiedOutside S) (hs' : e.IsUnramifiedOutside S')
    (bR esR : RP → List RealBlock) (bC esC : CP → List ComplexCharacterData) :
    completedPairEpsilonProduct e S bR esR bC esC 1 1 =
      completedPairEpsilonProduct e S' bR esR bC esC 1 1 := by
  classical
  funext s
  have aux (U : Finset (FinitePlace F)) (hu : e.IsUnramifiedOutside U) (hU : U ⊆ S ∪ S') :
      ∏ v ∈ U, e.finiteEpsilon v s = ∏ v ∈ S ∪ S', e.finiteEpsilon v s := by
    apply Finset.prod_subset hU
    intro v _ hv
    simp [FinitePairFactorChoice.finiteEpsilon,(hu v hv).2.2]
  unfold completedPairEpsilonProduct
  rw [aux S hs Finset.subset_union_left,aux S' hs' Finset.subset_union_right]

private theorem globalCharacter_ne_one (F : Type) [Field F] [NumberField F] :
    ∃ x : Adeles F, standardGlobalAdditiveCharacter F x ≠ 1 :=
  CuspidalWhittaker.exists_adelicCharacter_ne_one F

theorem exists_selfPairScalar (hT : IsTrivialOnSplitCentre T) (hT' : IsTrivialOnSplitCentre T')
    (hc : T.realization.IsContragredientOf T'.realization) : ∃ R, IsSelfPairScalar T T' R := by
  obtain ⟨D,h⟩ := exists_presentation_hasIrreducibleAdmissibleComponents.{0} T
  obtain ⟨P,h'⟩ := exists_presentation_hasIrreducibleAdmissibleComponents.{0} T'
  obtain ⟨⟨⟨e⟩,hR,hC⟩,S,_,_,_,_,_,hall⟩ := cuspidalPairGlobalFunctionalEquation.{0,0} F χ
    (globalCharacter_ne_one F) (standardGlobalAdditiveCharacter_diagonal F) r r T T' T' T
    (CuspidalOperatorRealization.isContragredientOf_symm hc) hc D P P D h h' h' h
  choose bR hbR using fun v => (hR v).2.1
  choose esR hesR using fun v => (hR v).2.2.1
  choose bC hbC using fun v => (hC v).2.1
  choose esC hesC using fun v => (hC v).2.2.1
  obtain ⟨_,hΛ⟩ := cuspidalPairPole.{0,0} F r r T T' hT hT' D P h h'
  obtain ⟨Λ,hL,hp,_⟩ := hΛ (FinitePairLChoice.ofFactorChoice e) bR esR hbR hesR bC esC hbC hesC
  exact ⟨_,D,P,h,h',e,S,bR,esR,bC,esC,Λ,(hall e).1,hbR,hesR,hbC,hesC,hp.meromorphic,hL,rfl⟩

/-- The sign holds for every allowed choice of the exceptional set,
archimedean parameters and completed L-function. -/
theorem IsSelfPairScalar.sign {R : ℂ → ℂ} (H : IsSelfPairScalar T T' R)
    (hT : IsTrivialOnSplitCentre T) (hT' : IsTrivialOnSplitCentre T')
    (hc : T.realization.IsContragredientOf T'.realization) : AnalyticAt ℂ R 0 ∧ R 0 = -1 := by
  obtain ⟨D,P,h,h',e,S,bR,esR,bC,esC,Λ,hs,hbR,hesR,hbC,hesC,hm,hL,rfl⟩ := H
  obtain ⟨_,S',_,_,_,_,_,hall⟩ := cuspidalPairGlobalFunctionalEquation.{0,0} F χ
    (globalCharacter_ne_one F) (standardGlobalAdditiveCharacter_diagonal F) r r T T' T' T
    (CuspidalOperatorRealization.isContragredientOf_symm hc) hc D P P D h h' h' h
  have hFE := (hall e).2 1 (fun v => standardGlobalAdditiveCharacter_isRealComponent F v.1 v.2)
    1 (fun v => standardGlobalAdditiveCharacter_isComplexComponent F v.1 v.2)
    bR esR esR bR hbR hesR hesR hbR bC esC esC bC hbC hesC hesC hbC
  rw [epsilon_eq hs (hall e).1]
  obtain ⟨_,hΛ⟩ := cuspidalPairPole.{0,0} F r r T T' hT hT' D P h h'
  obtain ⟨Λ',hL',hp,_⟩ := hΛ (FinitePairLChoice.ofFactorChoice e) bR esR hbR hesR bC esC hbC hesC
  have he : FunctionalEquationComparison.MeromorphicEq Λ Λ' := by
    obtain ⟨a,ha⟩ := hL
    obtain ⟨b,hb⟩ := hL'
    refine FunctionalEquationComparison.eq_on_halfplane_meromorphicEq (σ := max a b) hm
      hp.meromorphic fun z hz => ?_
    obtain ⟨_,x,hx,he₁⟩ := ha z ((le_max_left _ _).trans_lt hz)
    obtain ⟨_,y,hy,he₂⟩ := hb z ((le_max_right _ _).trans_lt hz)
    rw [he₁,he₂,hx.unique hy]
    rfl
  have hE : Meromorphic (completedPairEpsilonProduct e S' bR esR bC esC 1 1) := fun z =>
    (analyticAt_and_ne_zero_completedPairEpsilonProduct e S' bR esR bC esC 1 1 z).1.meromorphicAt
  rw [rankOneNormalizingScalar_congr hm hp.meromorphic hE he]
  exact rankOneNormalizingScalar_at_zero_of_swappedCompletedEquation (FinitePairLChoice.ofFactorChoice e)
    e S' bR esR bC esC 1 1 hp.meromorphic hL' hp ⟨rfl,hc⟩ hFE

local notation "N" => (r + r + 2)
local notation "A" => AdelicGroupPoints F (groupScheme (Fin (r + r + 2)) (CommRingCat.of F))

/-- Remove the completed scalar from a meromorphic continuation of the
swap integral and take the limit through nonzero parameters. -/
def IsNormalizedSwapLimit (T T' : CuspidalOperatorRealization F r) (φ : AdelicGL F N → ℂ)
    (g : A) (x : ℂ) : Prop :=
  ∃ (R : ℂ → ℂ) (σ : ℝ) (M : ℂ → ℂ), IsSelfPairScalar T T' R ∧
    IsBlockSwapLineContinuationAt F r r φ σ g M ∧
    Tendsto (fun z => M z / R z) (𝓝[≠] 0) (𝓝 x)

variable {φ : AdelicGL F (r + r + 2) → ℂ}
  {g : AdelicGroupPoints F (groupScheme (Fin (r + r + 2)) (CommRingCat.of F))} {x y : ℂ}

/-- Every continuation has the same ordinary punctured limit, the negative
of the normalized value. -/
theorem IsNormalizedSwapLimit.ordinary (H : IsNormalizedSwapLimit T T' φ g x)
    (hT : IsTrivialOnSplitCentre T) (hT' : IsTrivialOnSplitCentre T')
    (hc : T.realization.IsContragredientOf T'.realization)
    {σ : ℝ} {M : ℂ → ℂ} (hM : IsBlockSwapLineContinuationAt F r r φ σ g M) :
    Tendsto M (𝓝[≠] 0) (𝓝 (-x)) := by
  obtain ⟨R,τ,L,hR,hL,ht⟩ := H
  obtain ⟨ha,he⟩ := hR.sign hT hT' hc
  have hn : R 0 ≠ 0 := by simp [he]
  have hl := ht.mul (ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rw [he,mul_neg_one] at hl
  apply hl.congr'
  filter_upwards [hL.meromorphicEq hM 0,
    eventually_nhdsWithin_of_eventually_nhds (ha.continuousAt.eventually_ne hn)] with z hz hr
  exact (div_mul_cancel₀ _ hr).trans hz

theorem IsNormalizedSwapLimit.unique (H : IsNormalizedSwapLimit T T' φ g x)
    (H' : IsNormalizedSwapLimit T T' φ g y)
    (hT : IsTrivialOnSplitCentre T) (hT' : IsTrivialOnSplitCentre T')
    (hc : T.realization.IsContragredientOf T'.realization) : x = y := by
  have ⟨_,_,_,_,hM,_⟩ := H
  exact neg_injective (tendsto_nhds_unique (H.ordinary hT hT' hc hM) (H'.ordinary hT hT' hc hM))

theorem exists_unique_normalizedSwapLimit {ψ : AdelicGL F N → ℂ} (hT : IsTrivialOnSplitCentre T)
    (hT' : IsTrivialOnSplitCentre T') (hc : T.realization.IsContragredientOf T'.realization)
    (hφ : IsSection T T' ψ) (g : A) : ∃! x, IsNormalizedSwapLimit T T' ψ g x := by
  obtain ⟨σ,M,hM,hm,hp⟩ := (blockSwapPointEstimates hT hT' hφ).1 g
  obtain ⟨R,hR⟩ := exists_selfPairScalar hT hT' hc
  obtain ⟨ha,he⟩ := hR.sign hT hT' hc
  have h₀ := analyticAt_toMeromorphicNFOn_of_meromorphicOrderAt_nonneg hM
    (hp.1 0 (by simp) zero_ne_one)
  have ht : Tendsto M (𝓝[≠] 0) (𝓝 (toMeromorphicNFOn M Set.univ 0)) :=
    (h₀.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      ((meromorphicOn_univ.mpr hM).toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ 0))
  have H : IsNormalizedSwapLimit T T' ψ g (toMeromorphicNFOn M Set.univ 0 / R 0) :=
    ⟨R,σ,M,hR,⟨hM,hm⟩,ht.div (ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (by simp [he])⟩
  exact ⟨_,H,fun _ H' => H'.unique H hT hT' hc⟩

/-- At a nonzero input value, the exceptional normalized value is its negative.
In particular this criterion uses no prescribed value of a meromorphic
representative at the origin. -/
theorem IsNormalizedSwapLimit.exclusion_iff (H : IsNormalizedSwapLimit T T' φ g x)
    (hT : IsTrivialOnSplitCentre T) (hT' : IsTrivialOnSplitCentre T')
    (hc : T.realization.IsContragredientOf T'.realization) (hy : y ≠ 0) :
    ExcludesFixedValue (blockSwapPointIntegral F r r φ g) y ↔ x ≠ -y := by
  classical
  constructor
  · intro h hx
    obtain ⟨M,hM,ha,hn,σ,he⟩ := h hy
    have ht := H.ordinary hT hT' hc (M := M) (σ := σ) ⟨hM,he⟩
    rw [hx, neg_neg] at ht
    exact hn (tendsto_nhds_unique (ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ht)
  intro hx _
  have ⟨_,σ,M,_,hM,_⟩ := H
  have ht := H.ordinary hT hT' hc hM
  have hm : Meromorphic (Function.update M 0 (-x)) := fun z => (hM.1 z).update _ _
  refine ⟨_,hm,?_,?_,max 0 σ,?_⟩
  · apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _
      (continuousAt_update_same.mpr ht)
    exact (hm 0).eventually_analyticAt.mono fun _ ha => ha.differentiableAt
  · rw [Function.update_self]
    exact fun he => hx (neg_eq_iff_eq_neg.mp he)
  intro z hz
  have hn : z ≠ 0 := fun he => by simp [he] at hz
  rw [Function.update_of_ne hn]
  exact hM.2 z ((le_max_right _ _).trans_lt hz)

open AdelicBlockParabolic

/-- It is enough to compute the normalized value up to a nonnegative real
factor at each nonzero Levi evaluation. -/
theorem pointExclusion_of_nonneg_normalizedSwapLimit (hT : IsTrivialOnSplitCentre T)
    (h : ∀ (z : FullLevi F (blockShape r r)) (g : A),
      adelicHomeomorph F N g = (blockShape r r).leviEmbedding (Adeles F) z →
      blockSwapSchemeSection F r r φ g ≠ 0 → ∃ c : ℝ, 0 ≤ c ∧
        IsNormalizedSwapLimit T (dualRealization T) φ g (c * blockSwapSchemeSection F r r φ g)) :
    HasBlockSwapPointExclusion F r φ := by
  intro z g he hn
  obtain ⟨c,hc,H⟩ := h z g he hn
  have hd := isTrivialOnSplitCentre_dualRealization F r hT
  have ht := CuspidalOperatorRealization.isContragredientOf_symm
    (cuspidalContragredientExistence F r T).choose_spec
  refine (H.exclusion_iff hT hd ht hn).mpr (fun e => ?_) hn
  rw [← neg_one_mul (blockSwapSchemeSection F r r φ g)] at e
  have hneg := congrArg Complex.re (mul_right_cancel₀ hn e)
  simp only [Complex.ofReal_re,Complex.neg_re,Complex.one_re] at hneg
  linarith

end Langlands.Global.GeneralLinearResidual
