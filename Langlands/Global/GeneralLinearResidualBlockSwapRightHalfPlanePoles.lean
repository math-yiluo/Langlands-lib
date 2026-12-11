import Langlands.Global.GeneralLinearResidualBlockSwapStandardCompletedHolomorphy
import Langlands.Global.Factors.CuspidalPairPoleProfileMeromorphy
import Langlands.Global.Factors.CuspidalPairCompletedRightStripNonvanishing
import Langlands.Global.Factors.CuspidalPairPoleProof
import Langlands.Global.Factors.CuspidalPairBoundaryNonvanishingUniverseZeroProof
import Langlands.Global.Factors.CuspidalSplitCentreUnitaryProof

/-! # Poles of the block-swap integral on the closed right half-plane

If the completed normalization `M / r` of a meromorphic function `M` has only removable
singularities on `0 ≤ Re z`, where `r` is the rank-one normalizing scalar of a function `Λ` with
the simple pole profile of a completed pair L-function and without zeros on `1 ≤ Re s`, then `M`
is holomorphic on `0 ≤ Re z` off `z = 1`, with at most a simple pole at `1` which only occurs
under the pole condition of `Λ`. For the block-swap integral of a pair of cuspidal realizations
the pole condition is that the second realization is contragredient to the first. See the paired
Markdown. -/

noncomputable section

universe u

open scoped TensorProduct Classical ENNReal NNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.CuspidalPairEisenstein

open MeasureTheory NumberField Langlands.Automorphic InfinitePlaceFamily Langlands.Archimedean
open Langlands.NormalizedIntertwining.Archimedean GeneralLinearResidual Shahidi Semilocal Oneplace
open ArchimedeanPlaceModel ArchimedeanBridge ArchimedeanSection FiniteAdelicGL HarmonicAnalysis
  SmoothWeakIntegral OpenCellExhaustion FiniteTranslation

open private semilocalIntegral_of_kernel padicAdmissible shahidi_convergence_addHaar modulusScaling
  padicSmooth from Langlands.Global.Factors.CuspidalPairEisensteinPadicSemilocalIntertwining
open private component_openCellWeyl from
  Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanBridge

variable {F : Type u} [Field F] [NumberField F] {r t : ℕ}

local notation "N" => (r + t + 2)
local notation "Nv" => (r + 1 + (t + 1))
local notation "Rect" v:max => Matrix (Fin (t + 1)) (Fin (r + 1)) (FiniteCompletion F v)
local notation "MatInf" => Matrix (Fin (t + 1)) (Fin (r + 1)) (InfiniteAdeles F)
local notation "hm" => Nat.succ_pos r
local notation "hn" => Nat.succ_pos t
set_option quotPrecheck false in
local notation "padicData" v:max => (CompletionPadic.padicField v).canonicalTopologicalData

private local instance : MeasurableSpace (Matrix (Fin (t + 1)) (Fin (r + 1)) (Adeles F)) :=
  borel _
private local instance : BorelSpace (Matrix (Fin (t + 1)) (Fin (r + 1)) (Adeles F)) := ⟨rfl⟩
private local instance : MeasurableSpace MatInf := borel _
private local instance : BorelSpace MatInf := ⟨rfl⟩
private local instance : SecondCountableTopology (InfiniteAdeles F) :=
  infiniteAdeles_secondCountableTopology F
private local instance : SecondCountableTopology MatInf :=
  inferInstanceAs (SecondCountableTopology (Fin (t + 1) → Fin (r + 1) → InfiniteAdeles F))
private local instance : LocallyCompactSpace MatInf :=
  inferInstanceAs (LocallyCompactSpace (Fin (t + 1) → Fin (r + 1) → InfiniteAdeles F))
private local instance : (archimedeanOpenCellHaar F r t).IsAddHaarMeasure := by
  unfold archimedeanOpenCellHaar
  infer_instance
private local instance (v : FinitePlace F) : MeasurableSpace (FiniteCompletion F v) := borel _
private local instance (v : FinitePlace F) : BorelSpace (FiniteCompletion F v) := ⟨rfl⟩
private local instance (v : FinitePlace F) : SecondCountableTopology (FiniteCompletion F v) :=
  finiteCompletion_secondCountableTopology F v
private local instance (v : FinitePlace F) : LocallyCompactSpace (FiniteCompletion F v) :=
  (isCompact_adicCompletionIntegers F v).locallyCompactSpace_of_mem_nhds_of_addGroup
    ((Valued.isOpen_valuationSubring _).mem_nhds (v.adicCompletionIntegers F).zero_mem)
private local instance (v : FinitePlace F) : SigmaFinite (localBlockSwapMeasure r t v) := by
  unfold localBlockSwapMeasure
  infer_instance


/-! ### The factorization -/

variable [CompactSpace (AdeleQuotient F)]
  {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
  (D : CuspidalSpectralPresentation.{u, u} T)
  (Dd : CuspidalSpectralPresentation.{u, u} (dualRealization T'))

open private Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctionsAutomorphicForms
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctionsAutomorphicFormsSpace
  from Langlands.Global.Factors.CuspidalPairEisensteinPadicLocalSlice

attribute [local instance] Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctionsAutomorphicForms
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctionsAutomorphicFormsSpace

attribute [local instance] leviCoefficientsAddCommGroup jointFiniteGroup

set_option synthInstance.maxHeartbeats 100000

local notation "π₁" v:max => SmoothRep.representation (D.localFactor v)
local notation "π₂" v:max => SmoothRep.representation (Dd.localFactor v)


open CompletionPadic (padicField)

set_option quotPrecheck false in
local notation "canonRep" v:max k:max P:max h:max =>
  @CategoryTheory.ObjectProperty.FullSubcategory.mk _ _
    (@smoothRepProperty ℂ (Langlands.GeneralLinear k (padicField v).Carrier) _ _
      ((padicField v).canonicalTopologicalData.generalLinearTopology k)) P h

set_option quotPrecheck false in
local notation "twoBlocks" v:max =>
  Classification.twoBlockFactors (Nat.succ_pos r) (Nat.succ_pos t)
    (canonRep v (r + 1) (D.localFactor v).obj (padicSmooth v (D.localFactor v)))
    (canonRep v (t + 1) (Dd.localFactor v).obj (padicSmooth v (Dd.localFactor v)))

set_option quotPrecheck false in
local notation "FinFamily" v:max =>
  (letI := (padicField v).canonicalTopologicalData.topology;
    Langlands.NormalizedIntertwining.RationalFamily (twoBlocks v)
      (Langlands.NormalizedIntertwining.permutedBlocks
        (Equiv.swap (0 : Fin 2) 1 : Equiv.Perm (Fin 2)) (twoBlocks v))
      id (Langlands.NormalizedIntertwining.permutedParameter
        (Equiv.swap (0 : Fin 2) 1 : Equiv.Perm (Fin 2))))

open LocalFactor.Archimedean
open Langlands.Global.CuspidalPairFunctionalEquation (FinitePairFactorChoice
  HasIrreducibleAdmissibleComponents)
open Langlands.Global.CuspidalPairPoles (omittedPairDenominator completedPairEpsilonProduct
  FinitePairLChoice archimedeanPairProduct omittedPairDenominator_mul_meromorphicEq_partial
  analyticAt_omittedPairDenominator analyticAt_and_ne_zero_completedPairEpsilonProduct)
open Langlands.NormalizedIntertwining.Archimedean (realParameterSystem complexParameterSystem)
open RankinSelbergGlobal (rectangleMeasure)
open AdelicBlockEisensteinGeometry (standardCompactPoints)
open FunctionalEquationComparison (MeromorphicEq NonzeroMeromorphic)
open CuspidalPairBoundaryNonvanishing (IsPartialPairLFunction)

variable {Td : CuspidalOperatorRealization F r} {Td₂ : CuspidalOperatorRealization F t}
  {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles F)}
  {P₂ : CuspidalSpectralPresentation.{u, u} T'} {Pd : CuspidalSpectralPresentation.{u, u} Td}
  {Pd₂ : CuspidalSpectralPresentation.{u, u} Td₂}


local notation "RP" => {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsReal v}
local notation "CP" =>
  {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsComplex v}

open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)

open CuspidalPairPoles (HasSimplePoleProfile IsTrivialOnSplitCentre cuspidalPairPole
  completedPair_analyticAt_and_ne_zero_of_one_lt_re
  completedPair_meromorphicOrderAt_nonpos_on_one_line)

/-- `M` is holomorphic on the closed right half-plane `0 ≤ Re z` except possibly at `z = 1`, where
it has at most a simple pole, and a pole there only if `cond` holds. The conditions are stated
through the meromorphic order of `M`, so the values of `M` at isolated points do not matter. -/
def HasRightHalfPlanePoleProfile (M : ℂ → ℂ) (cond : Prop) : Prop :=
  (∀ z₀ : ℂ, 0 ≤ z₀.re → z₀ ≠ 1 → 0 ≤ meromorphicOrderAt M z₀) ∧
    (-1 : WithTop ℤ) ≤ meromorphicOrderAt M 1 ∧ (meromorphicOrderAt M 1 < 0 → cond)

/-- The order of `M` at `z₀` is at least the order `ord Λ z₀ - ord Λ (z₀ + 1)` of the rank-one
normalizing scalar, when `M / r` agrees near `z₀`, off `z₀`, with a function analytic at `z₀`. -/
theorem meromorphicOrderAt_sub_le_of_eventuallyEq_analyticAt {Λ E M : ℂ → ℂ} {cond : Prop}
    (hΛ : HasSimplePoleProfile Λ cond)
    (hfin : ∀ z : ℂ, meromorphicOrderAt Λ z ≠ ⊤)
    (hE : ∀ s : ℂ, AnalyticAt ℂ E s ∧ E s ≠ 0)
    {z₀ : ℂ} {G : ℂ → ℂ} (hG : AnalyticAt ℂ G z₀)
    (hEq : blockSwapCompletedNormalizedValue M Λ E =ᶠ[𝓝[≠] z₀] G) :
    meromorphicOrderAt Λ z₀ - meromorphicOrderAt Λ (z₀ + 1) ≤ meromorphicOrderAt M z₀ := by
  have hΛm : Meromorphic Λ := hΛ.meromorphic
  have hΛ1 : ∀ z, MeromorphicAt (fun s => Λ (s + 1)) z := fun z =>
    meromorphicAt_fun_comp_add_const_iff_meromorphicAt.mpr (hΛm (z + 1))
  have hqm : Meromorphic (fun s => Λ s / (Λ (s + 1) * E s)) := fun z =>
    (hΛm z).fun_div ((hΛ1 z).fun_mul (hE z).1.meromorphicAt)
  have hEord : meromorphicOrderAt E z₀ = 0 :=
    (hE z₀).1.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (hE z₀).2
  have hqord : meromorphicOrderAt (fun s => Λ s / (Λ (s + 1) * E s)) z₀ =
      meromorphicOrderAt Λ z₀ - meromorphicOrderAt Λ (z₀ + 1) := by
    change meromorphicOrderAt (Λ / ((fun s => Λ (s + 1)) * E)) z₀ = _
    rw [meromorphicOrderAt_div (hΛm z₀) ((hΛ1 z₀).mul (hE z₀).1.meromorphicAt),
      meromorphicOrderAt_mul (hΛ1 z₀) (hE z₀).1.meromorphicAt, hEord, add_zero,
      meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt]
  have hr : rankOneNormalizingScalar Λ E =ᶠ[𝓝[≠] z₀] fun s => Λ s / (Λ (s + 1) * E s) :=
    (meromorphicOn_univ.mpr hqm).toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ z₀)
  have hrm : MeromorphicAt (rankOneNormalizingScalar Λ E) z₀ :=
    meromorphicOn_univ.mp (meromorphicNFOn_toMeromorphicNFOn _ _).meromorphicOn z₀
  have hrord : meromorphicOrderAt (rankOneNormalizingScalar Λ E) z₀ =
      meromorphicOrderAt Λ z₀ - meromorphicOrderAt Λ (z₀ + 1) :=
    (meromorphicOrderAt_congr hr).trans hqord
  have hrfin : meromorphicOrderAt (rankOneNormalizingScalar Λ E) z₀ ≠ ⊤ := by
    rw [hrord]
    obtain ⟨m, hmΛ⟩ := WithTop.ne_top_iff_exists.mp (hfin z₀)
    obtain ⟨n, hnΛ⟩ := WithTop.ne_top_iff_exists.mp (hfin (z₀ + 1))
    rw [← hmΛ, ← hnΛ, ← WithTop.LinearOrderedAddCommGroup.coe_sub]
    exact WithTop.coe_ne_top
  have hne : ∀ᶠ s in 𝓝[≠] z₀, rankOneNormalizingScalar Λ E s ≠ 0 :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hrm).mp hrfin
  have hprod : M =ᶠ[𝓝[≠] z₀] fun s => rankOneNormalizingScalar Λ E s * G s := by
    filter_upwards [hEq, hne] with s hs hns
    have hs' : M s / rankOneNormalizingScalar Λ E s = G s := hs
    exact ((div_eq_iff hns).mp hs').trans (mul_comm _ _)
  rw [meromorphicOrderAt_congr hprod]
  change _ ≤ meromorphicOrderAt (rankOneNormalizingScalar Λ E * G) z₀
  rw [meromorphicOrderAt_mul hrm hG.meromorphicAt, ← hrord]
  exact le_add_of_nonneg_right hG.meromorphicOrderAt_nonneg

private theorem int_of_poleProfile {Λ : ℂ → ℂ} {cond : Prop} (hΛ : HasSimplePoleProfile Λ cond)
    {s : ℂ} (hs : s ∈ ({0, 1} : Set ℂ)) {m : ℤ} (hmΛ : (m : WithTop ℤ) = meromorphicOrderAt Λ s) :
    -1 ≤ m ∧ (m < 0 ↔ cond) := by
  obtain ⟨_, h1, h2⟩ := hΛ.2 s hs
  rw [← hmΛ] at h1 h2
  have h1' : ((-1 : ℤ) : WithTop ℤ) ≤ (m : WithTop ℤ) := h1
  refine ⟨WithTop.coe_le_coe.mp h1', ?_⟩
  rw [← h2]
  exact WithTop.coe_lt_coe.symm

/-- **Poles on the closed right half-plane.** Let `Λ` have the simple pole profile for the
condition `cond` and nonpositive order on `1 ≤ Re s`, let `E` be entire and nowhere zero, and
let `M` be meromorphic with `M / r` having only removable singularities on `0 ≤ Re z`, where `r`
is the rank-one normalizing scalar of `Λ` and `E`. Then `M` has nonnegative order at every `z₀`
with `0 ≤ Re z₀` and `z₀ ≠ 1`; at `1` its order is at least `-1`, and negative only if `cond`
holds. -/
theorem blockSwap_hasRightHalfPlanePoleProfile {Λ E M : ℂ → ℂ} {cond : Prop}
    (hΛ : HasSimplePoleProfile Λ cond)
    (hnz : ∀ s : ℂ, 1 ≤ s.re → meromorphicOrderAt Λ s ≤ 0)
    (hE : ∀ s : ℂ, AnalyticAt ℂ E s ∧ E s ≠ 0)
    (hrem : HasRemovableSingularitiesOnClosedRightHalfPlane
      (blockSwapCompletedNormalizedValue M Λ E)) :
    HasRightHalfPlanePoleProfile M cond := by
  have hΛm : Meromorphic Λ := hΛ.meromorphic
  have h2 : meromorphicOrderAt Λ 2 ≠ ⊤ := by
    intro h
    have h' := hnz 2 (by norm_num)
    rw [h] at h'
    exact absurd h' (by simp)
  have hfin : ∀ z : ℂ, meromorphicOrderAt Λ z ≠ ⊤ := fun z =>
    (meromorphicOn_univ.mpr hΛm).meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ 2) (Set.mem_univ z) h2
  have hbound : ∀ z₀ : ℂ, 0 ≤ z₀.re → ∃ m n : ℤ, (m : WithTop ℤ) = meromorphicOrderAt Λ z₀ ∧
      (n : WithTop ℤ) = meromorphicOrderAt Λ (z₀ + 1) ∧ n ≤ 0 ∧
      ((m - n : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt M z₀ := by
    intro z₀ hz₀
    obtain ⟨G, hG, hEq⟩ := hrem z₀ hz₀
    obtain ⟨m, hmΛ⟩ := WithTop.ne_top_iff_exists.mp (hfin z₀)
    obtain ⟨n, hnΛ⟩ := WithTop.ne_top_iff_exists.mp (hfin (z₀ + 1))
    have hle := meromorphicOrderAt_sub_le_of_eventuallyEq_analyticAt hΛ hfin hE hG hEq
    have hn0 := hnz (z₀ + 1) (by simp only [Complex.add_re, Complex.one_re]; linarith)
    rw [← hmΛ, ← hnΛ, ← WithTop.LinearOrderedAddCommGroup.coe_sub] at hle
    rw [← hnΛ] at hn0
    exact ⟨m, n, hmΛ, hnΛ, WithTop.coe_le_coe.mp hn0, hle⟩
  have hana : ∀ z : ℂ, z ∉ ({0, 1} : Set ℂ) → 0 ≤ meromorphicOrderAt Λ z := fun z hz =>
    (hΛ.1.analyticAt (((Set.finite_singleton (1 : ℂ)).insert 0).isClosed.isOpen_compl.mem_nhds
      hz)).meromorphicOrderAt_nonneg
  refine ⟨fun z₀ hz₀ hz₁ => ?_, ?_⟩
  · obtain ⟨m, n, hmΛ, hnΛ, hn0, hle⟩ := hbound z₀ hz₀
    refine le_trans ?_ hle
    rw [← WithTop.coe_zero, WithTop.coe_le_coe]
    by_cases h0 : z₀ = 0
    · subst h0
      rw [zero_add] at hnΛ
      obtain ⟨hm1, hmc⟩ := int_of_poleProfile hΛ (by simp) hmΛ
      obtain ⟨hn1, hnc⟩ := int_of_poleProfile hΛ (by simp) hnΛ
      by_cases hc : cond
      · have := hmc.mpr hc
        have := hnc.mpr hc
        omega
      · have := mt hmc.mp hc
        have := mt hnc.mp hc
        omega
    · have hm0 := hana z₀ (by simp [h0, hz₁])
      rw [← hmΛ, ← WithTop.coe_zero, WithTop.coe_le_coe] at hm0
      omega
  · obtain ⟨m, n, hmΛ, hnΛ, hn0, hle⟩ := hbound 1 (by norm_num)
    obtain ⟨hm1, hmc⟩ := int_of_poleProfile hΛ (by simp) hmΛ
    refine ⟨le_trans ?_ hle, fun hlt => hmc.mp ?_⟩
    · have : (-1 : ℤ) ≤ m - n := by omega
      exact WithTop.coe_le_coe.mpr this
    · have hlt' : ((m - n : ℤ) : WithTop ℤ) < ((0 : ℤ) : WithTop ℤ) := lt_of_le_of_lt hle hlt
      have := WithTop.coe_lt_coe.mp hlt'
      omega

/-- A meromorphic function of nonnegative order at `z₀` has a normal form analytic at `z₀`. -/
theorem analyticAt_toMeromorphicNFOn_of_meromorphicOrderAt_nonneg {M : ℂ → ℂ} (hM : Meromorphic M)
    {z₀ : ℂ} (h : 0 ≤ meromorphicOrderAt M z₀) :
    AnalyticAt ℂ (toMeromorphicNFOn M Set.univ) z₀ :=
  ((hM z₀).meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp h).congr
    (toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds (meromorphicOn_univ.mpr hM)
      (Set.mem_univ z₀)).symm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- **Poles of the block-swap integral of a cuspidal pair on the closed right half-plane.** Let
`T`, `T'` be cuspidal realizations trivial on the split components of their centres, with
`dualRealization T'` of unitary central character, and assume the local holomorphy inputs
`BlockSwapLocalHolomorphyInputs`. Under the hypotheses of
`blockSwapCompletedNormalizedValue_removableSingularities_standard` on the presentations, the
finite set `S`, the section `φ` and the measures, there is `σ` such that for every standard
compact point `g` some meromorphic `M`, equal to the block-swap integral of `φ` at `g` on
`σ < Re z`, is holomorphic on `0 ≤ Re z` off `z = 1` and has at most a simple pole at `1`; a pole
at `1` only occurs if `r = t` and `T` realizes the contragredient of `T'`. -/
theorem blockSwapIntegral_hasRightHalfPlanePoleProfile
    (hloc : BlockSwapLocalHolomorphyInputs.{u})
    (hsT : IsTrivialOnSplitCentre T) (hsT' : IsTrivialOnSplitCentre T')
    (hT' : HasUnitaryCentralCharacter (dualRealization T'))
    {h : HasIrreducibleAdmissibleComponents D}
    {h₂ : HasIrreducibleAdmissibleComponents P₂}
    {hd : HasIrreducibleAdmissibleComponents Pd}
    {hd₂ : HasIrreducibleAdmissibleComponents Pd₂}
    (e : FinitePairFactorChoice ψ D P₂ Pd Pd₂ h h₂ hd hd₂)
    (S : Finset (FinitePlace F)) (hD : D.exceptional ⊆ S) (hP₂ : P₂.exceptional ⊆ S)
    (hDd : Dd.exceptional ⊆ S)
    (hI : ∀ v : S, (Dd.localComponent v.1).IsIrreducible)
    (hA : ∀ v : S, (Dd.localComponent v.1).IsAdmissible)
    {φ : AdelicGL F N → ℂ} (hφ : IsSection T T' φ) (hsph : IsSphericalSectionOutside T T' S φ)
    (hspan : HasFiniteSliceSpan D.finiteSlice.subspace Dd.finiteSlice.subspace φ)
    (hπ₁ : ∀ v ∈ S, (D.localFactor v).IsAdmissible)
    (hπ₁simple : ∀ v ∈ S,
      IsSimpleModule (MonoidAlgebra ℂ (FiniteLocalGL F (r + 1) v)) (π₁ v).asModule)
    (hπ₂ : ∀ v ∈ S, (Dd.localFactor v).IsAdmissible)
    (hπ₂simple : ∀ v ∈ S,
      IsSimpleModule (MonoidAlgebra ℂ (FiniteLocalGL F (t + 1) v)) (π₂ v).asModule)
    (μS : ∀ v : S, Measure (Rect v.1)) [∀ v, (μS v).IsAddHaarMeasure]
    (hμS : ∀ v : S, HEq (μS v) (@RankinSelberg.rectangularMeasure _ _
      (padicField v.1).canonicalTopologicalData.topology
      (@borel _ (padicField v.1).canonicalTopologicalData.topology) (e.measure v.1) (t + 1) (r + 1)))
    (μ : ∀ i : Index F, AdditiveHaarMeasure (placeField i))
    (aR : RP → ℝˣ) (aC : CP → ℂˣ) :
    ∃ σ : ℝ, ∀ g ∈ standardCompactPoints F N, ∃ M : ℂ → ℂ, Meromorphic M ∧
      (∀ z : ℂ, σ < z.re → M z = blockSwapStandardIntegral F r t
        (blockSwapSchemeSection F r t φ) (z • lineParameter F r t) g) ∧
      HasRightHalfPlanePoleProfile M
        (∃ hrt : r = t, OperatorRealization.IsContragredientOf (n := t + 1)
          (hrt ▸ T.realization) T'.realization) := by
  have hT : HasUnitaryCentralCharacter T := cuspidalSplitCentreUnitaryCentralCharacter F r T hsT
  obtain ⟨bR, bR', bC, bC', hbC, hbC', esR, esC, e₀, e₁, dR, dC, hparR, hparC, he₀, he₁, hrest⟩ :=
    blockSwapCompletedNormalizedValue_removableSingularities_standard D Dd hloc hT hT' e S hD hP₂
      hDd hI hA hφ hsph hspan hπ₁ hπ₁simple hπ₂ hπ₂simple μS hμS μ aR aC
  obtain ⟨-, hΛexists⟩ := cuspidalPairPole.{u, u} F r t T T' hsT hsT' D P₂ h h₂
  obtain ⟨Λ, hΛc, hprof, -⟩ := hΛexists (FinitePairLChoice.ofFactorChoice e) bR esR
    (fun v => (hparR v).1) (fun v => (hparR v).2.2) bC esC (fun v => (hparC v).1)
    (fun v => (hparC v).2.2)
  obtain ⟨⟨L, hL⟩, -⟩ := cuspidalPairBoundaryNonvanishing.{u, u} F r t T T' hT
    (cuspidalSplitCentreUnitaryCentralCharacter F t T' hsT') D P₂ S hD hP₂
  obtain ⟨P₀, Q₀, Q, cf, P, κ, a₁, -, -, -, κ₀, -, σ, hM⟩ := hrest hprof.meromorphic hΛc hL
  refine ⟨σ, fun g hg => ?_⟩
  obtain ⟨d, f_fin, Λf, f_inf, M, hMm, hMint, -, hrem⟩ := hM g hg
  refine ⟨M, hMm, hMint, ?_⟩
  have hnz : ∀ s : ℂ, 1 ≤ s.re → meromorphicOrderAt Λ s ≤ 0 := by
    intro s hs
    rcases hs.lt_or_eq with hs | hs
    · obtain ⟨ha, hne⟩ := completedPair_analyticAt_and_ne_zero_of_one_lt_re hsT hsT'
        (FinitePairLChoice.ofFactorChoice e) bR esR bC esC hprof hΛc hs
      exact (ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hne).le
    · have hs' : s = 1 + (s.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [← hs]
      rw [hs']
      exact completedPair_meromorphicOrderAt_nonpos_on_one_line hsT hsT'
        (FinitePairLChoice.ofFactorChoice e) bR esR bC esC hprof.meromorphic hΛc s.im
  exact blockSwap_hasRightHalfPlanePoleProfile hprof hnz
    (analyticAt_and_ne_zero_completedPairEpsilonProduct e S (fun v => dR v 0)
      (fun v => (dR v 1).map realParameterSystem.dual) (fun v => dC v 0)
      (fun v => (dC v 1).map complexParameterSystem.dual) aR aC) hrem

end Langlands.Global.CuspidalPairEisenstein
