import Langlands.Global.GeneralLinearResidualBlockSwapSelfPairResidue
import Langlands.Global.GeneralLinearResidualBlockSwapGeneralPoint

/-! # The block-swap normalization and its poles at adelic points integral outside `S`

For cuspidal realizations `T` of `GL_{r+1}` and `T'` of `GL_{t+1}`, a section `φ` spherical
outside a finite set `S` of finite places, and the block-swap intertwining integral `M(z)` of `φ`
along the line `z λ₁`, this module extends the completed normalization of `M`, its removable
singularities, its pole profile on the closed right half-plane and its residue at `z = 1` from
adelic points in the standard compact set to every adelic point `g` integral outside `S`
(`GeneralLinearResidual.IsIntegralOutside`). The proofs follow the standard-compact versions in
`GeneralLinearResidualBlockSwapCompletedGlobalNormalization`,
`GeneralLinearResidualBlockSwapStandardCompletedNormalization`,
`GeneralLinearResidualBlockSwapStandardCompletedHolomorphy`,
`GeneralLinearResidualBlockSwapRightHalfPlanePoles` and `GeneralLinearResidualBlockSwapSelfPairResidue`,
with the integrability and the meromorphic line continuation of the block-swap integral at
arbitrary adelic points from `GeneralLinearResidualBlockSwapGeneralPoint` in place of their
standard-compact versions.

The predicate `IsBlockSwapLineContinuationAt F r t φ σ g M` says that `M` is a meromorphic
function equal to the block-swap integral at `g` on `σ < Re z`. Two such continuations agree as
meromorphic germs everywhere, so the pole profile holds for every continuation at a point
integral outside `S`
(`blockSwapIntegral_hasRightHalfPlanePoleProfile_of_isBlockSwapLineContinuationAt`).

This is the analytic input of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §III.1, for a
maximal parabolic subgroup with two cuspidal blocks. -/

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


local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)

/-! ### Continuations of the block-swap integral along the line -/

variable (F r t) in
/-- **A continuation of the block-swap integral at `g` along the line `z λ₁`.** The function
`M : ℂ → ℂ` is meromorphic on `ℂ` and equals the block-swap intertwining integral of the section
`φ` at the parameter `z λ₁` and the adelic point `g` for every `z` with `σ < Re z`. By the
identity theorem two such functions agree as meromorphic germs at every point
(`IsBlockSwapLineContinuationAt.meromorphicEq`), so their orders and residues agree everywhere. -/
def IsBlockSwapLineContinuationAt (φ : AdelicGL F N → ℂ) (σ : ℝ) (g : AdelicGroupPoints F GLG)
    (M : ℂ → ℂ) : Prop :=
  Meromorphic M ∧ ∀ z : ℂ, σ < z.re →
    M z = blockSwapStandardIntegral F r t (blockSwapSchemeSection F r t φ)
      (z • lineParameter F r t) g

/-- Two continuations of the block-swap integral at the same point `g`, possibly valid on
different half-planes, agree as meromorphic germs at every point of `ℂ`. -/
theorem IsBlockSwapLineContinuationAt.meromorphicEq {φ : AdelicGL F N → ℂ} {σ σ' : ℝ}
    {g : AdelicGroupPoints F GLG} {M M' : ℂ → ℂ}
    (hM : IsBlockSwapLineContinuationAt F r t φ σ g M)
    (hM' : IsBlockSwapLineContinuationAt F r t φ σ' g M') :
    FunctionalEquationComparison.MeromorphicEq M M' :=
  FunctionalEquationComparison.eq_on_halfplane_meromorphicEq (σ := max σ σ') hM.1 hM'.1
    fun z hz => (hM.2 z ((le_max_left _ _).trans_lt hz)).trans
      (hM'.2 z ((le_max_right _ _).trans_lt hz)).symm

/-- The right half-plane pole profile depends only on the meromorphic germs of `M`. -/
theorem HasRightHalfPlanePoleProfile.of_meromorphicEq {M M' : ℂ → ℂ} {cond : Prop}
    (h : HasRightHalfPlanePoleProfile M cond)
    (heq : FunctionalEquationComparison.MeromorphicEq M M') :
    HasRightHalfPlanePoleProfile M' cond := by
  obtain ⟨h₀, h₁, h₂⟩ := h
  refine ⟨fun z₀ hz hne => ?_, ?_, fun hlt => h₂ ?_⟩
  · rw [← meromorphicOrderAt_congr (heq z₀)]
    exact h₀ z₀ hz hne
  · rw [← meromorphicOrderAt_congr (heq 1)]
    exact h₁
  · rwa [meromorphicOrderAt_congr (heq 1)]

/-- A residue at `z₀` depends only on the germ of `f` on a punctured neighbourhood of `z₀`. -/
theorem HasResidueAt.congr {f f' : ℂ → ℂ} {z₀ w : ℂ} (h : HasResidueAt f z₀ w)
    (heq : f =ᶠ[𝓝[≠] z₀] f') : HasResidueAt f' z₀ w :=
  Filter.Tendsto.congr' (heq.mono fun z hz => congrArg ((z - z₀) * ·) hz) h

/-- Two continuations of the block-swap integral at the same point `g` have the same right
half-plane pole profile. -/
theorem IsBlockSwapLineContinuationAt.hasRightHalfPlanePoleProfile_iff {φ : AdelicGL F N → ℂ}
    {σ σ' : ℝ} {g : AdelicGroupPoints F GLG} {M M' : ℂ → ℂ}
    (hM : IsBlockSwapLineContinuationAt F r t φ σ g M)
    (hM' : IsBlockSwapLineContinuationAt F r t φ σ' g M') {cond : Prop} :
    HasRightHalfPlanePoleProfile M cond ↔ HasRightHalfPlanePoleProfile M' cond :=
  ⟨fun h => h.of_meromorphicEq (hM.meromorphicEq hM'),
    fun h => h.of_meromorphicEq (hM'.meromorphicEq hM)⟩

/-- Two continuations of the block-swap integral at the same point `g` have the same residues. -/
theorem IsBlockSwapLineContinuationAt.hasResidueAt_iff {φ : AdelicGL F N → ℂ} {σ σ' : ℝ}
    {g : AdelicGroupPoints F GLG} {M M' : ℂ → ℂ}
    (hM : IsBlockSwapLineContinuationAt F r t φ σ g M)
    (hM' : IsBlockSwapLineContinuationAt F r t φ σ' g M') {z₀ w : ℂ} :
    HasResidueAt M z₀ w ↔ HasResidueAt M' z₀ w :=
  ⟨fun h => h.congr (hM.meromorphicEq hM' z₀), fun h => h.congr (hM'.meromorphicEq hM z₀)⟩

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

open GeneralLinearResidual (IsIntegralOutside exists_integrable_blockSwapTwistedKernel_of_any
  exists_meromorphic_blockSwapStandardIntegral_of_any)

section CompletedGlobal

variable {π : ∀ i : Index F, Blocks (placeField i) (blockShape r t)}
  (e₀ : ∀ i, (π i (0 : Fin 2)).KFinite ≃ₗ[ℂ] T.placeDensityModels.subspace i)
  (e₁ : ∀ i, (π i (1 : Fin 2)).KFinite ≃ₗ[ℂ] (dualRealization T').placeDensityModels.subspace i)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- **The completed normalization of the block-swap intertwining integral.** Under the hypotheses of
`blockSwapArchimedeanIntegral_eq_omittedScalar_mul`, with the local components of `Dd` at `S`
irreducible and admissible, `D`, `P₂` and `Dd` unramified outside `S`, a section `φ` spherical
outside `S`, admissible permuted archimedean blocks, a completed pair L-function `Λ` of the pair
data of the completion and a partial pair L-function `L` of `D` and `P₂`, there are normalized
presentations `Q v` and `P i` with their certificates, constants `cf v`, `κ i` and `a₁` as in
`blockSwapArchimedeanIntegral_eq_omittedScalar_mul`, a nonzero constant `κ₀` and `σ` such that for
every adelic point `g` integral outside `S` there are flat data and a meromorphic function `M` equal
to the ordinary block-swap integral at `z λ₁` and `g` for `σ < Re z`, whose completed normalization
agrees as meromorphic germs with `κ₀` times the global normalized value at `g`. -/
theorem blockSwapCompletedNormalizedValue_meromorphicEq_of_isIntegralOutside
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
    (μS : ∀ v : S, Measure (Rect v.1)) [∀ v, (μS v).IsAddHaarMeasure]
    (hμS : ∀ v : S, HEq (μS v) (@RankinSelberg.rectangularMeasure _ _
      (padicField v.1).canonicalTopologicalData.topology
      (@borel _ (padicField v.1).canonicalTopologicalData.topology) (e.measure v.1) (t + 1) (r + 1)))
    (μ : ∀ i : Index F, AdditiveHaarMeasure (placeField i))
    (hJ : JointBlockSwapFlatFactorizationStatement r t e₀ e₁ D Dd S φ μS μ)
    (dR : {v : InfinitePlace F // v.IsReal} → Fin 2 → List RealBlock)
    (dC : {v : InfinitePlace F // v.IsComplex} → Fin 2 → List ComplexCharacterData)
    (aR : {v : InfinitePlace F // v.IsReal} → ℝˣ)
    (aC : {v : InfinitePlace F // v.IsComplex} → ℂˣ)
    {P₀ P' : ∀ i, MeromorphicFamily
      (B' := NormalizedIntertwining.permutedShape (blockShape r t) LocalJacquet.swapBlocks) (π i)
      (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i)) id
      (NormalizedIntertwining.permutedParameter (B := blockShape r t) LocalJacquet.swapBlocks)}
    (hP : ∀ i, IsNormalizedPresentationWith (standardPlaceSystem i) (standardPlaceUnits aR aC i)
      (B := blockShape r t) LocalJacquet.swapBlocks (π i) (standardPlaceParams dR dC i)
      (P₀ i) (P' i))
    (hadm : ∀ i j, IsAdmissibleGKModule
      ((permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i)) j).gkRep)
    {Λ L : ℂ → ℂ} (hΛ : Meromorphic Λ)
    (hc : (FinitePairLChoice.ofFactorChoice e).IsCompletedLFunction
      (archimedeanPairProduct (fun v => dR v 0) (fun v => (dR v 1).map realParameterSystem.dual)
        (fun v => dC v 0) (fun v => (dC v 1).map complexParameterSystem.dual)) Λ)
    (hL : IsPartialPairLFunction D P₂ hD hP₂ L) :
    ∃ (Q₀ Q : ∀ v : S, FinFamily v.1) (cf : S → ℂ)
      (P : ∀ i, MeromorphicFamily
        (B' := NormalizedIntertwining.permutedShape (blockShape r t) LocalJacquet.swapBlocks)
        (π i) (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i)) id
        (NormalizedIntertwining.permutedParameter (B := blockShape r t) LocalJacquet.swapBlocks))
      (κ : Index F → ℝ≥0) (a₁ : ℝ),
      (∀ v : S, (letI := (padicField v.1).canonicalTopologicalData.topology;
          Langlands.NormalizedIntertwining.IsNormalizedPresentationWith.{u, u} (padicField v.1)
            (e.additive v.1) ⟨e.measure v.1, e.measure_spec v.1⟩ (Equiv.swap (0 : Fin 2) 1)
            (twoBlocks v.1) (fun _ _ => e.lPolynomial v.1) (fun _ _ => e.epsilon v.1)
            (Q₀ v) (Q v)) ∧ cf v ≠ 0) ∧
      (∀ i, IsNormalizedPresentationWith (standardPlaceSystem i) (standardPlaceUnits aR aC i)
          (B := blockShape r t) LocalJacquet.swapBlocks (π i) (standardPlaceParams dR dC i)
          (P₀ i) (P i) ∧
        0 < κ i ∧ (μ i).measure =
          κ i • ((standardPlaceSystem i).selfDualMeasure (standardPlaceUnits aR aC i)).measure) ∧
      (∀ s : ℂ, a₁ < s.re →
        (∀ v : S, (Q v).IsRegularAt
          (Langlands.NormalizedIntertwining.balancedTwoBlockParameter s)) ∧
        ∀ i, (P i).IsRegularAt (placeParameter r t s)) ∧
      ∃ κ₀ : ℝ≥0, κ₀ ≠ 0 ∧ ∃ σ : ℝ, ∀ g : AdelicGroupPoints F GLG,
          IsIntegralOutside S (GeneralLinearGroupPoints.adelicHomeomorph F N g) →
        ∃ (d : ℕ) (f_fin : Fin d → ∀ v : S,
            (padicData v.1).ShahidiSourceSpace hm hn 0 (π₁ v.1) (π₂ v.1))
          (Λf : Fin d → (⨂[ℂ] v : S, PairSpace D Dd v.1) →ₗ[ℂ] PairFinite T (dualRealization T'))
          (f_inf : Fin d → ∀ i, inducedKFinite (π i) (placeParameter r t 0)) (M : ℂ → ℂ),
          Meromorphic M ∧
          (∀ z : ℂ, σ < z.re → M z = blockSwapStandardIntegral F r t
            (blockSwapSchemeSection F r t φ) (z • lineParameter F r t) g) ∧
          MeromorphicEq (blockSwapCompletedNormalizedValue M Λ
              (completedPairEpsilonProduct e S (fun v => dR v 0)
                (fun v => (dR v 1).map realParameterSystem.dual) (fun v => dC v 0)
                (fun v => (dC v 1).map complexParameterSystem.dual) aR aC))
            (fun z => ((κ₀ : ℝ) : ℂ) * blockSwapGlobalNormalizedValue e₀ e₁ D Dd S μS μ Q P cf κ z
              (GeneralLinearGroupPoints.adelicHomeomorph F N g) Λf f_fin f_inf) := by
  obtain ⟨Q₀, Q, cf, P, κ, a₁, hQc, hPc, hreg, hfac⟩ :=
    blockSwapArchimedeanIntegral_eq_omittedScalar_mul e₀ e₁ D Dd e S hI hA hφ hsph.1 μS hμS μ hJ
      dR dC aR aC hP
  obtain ⟨κ₀, hκ₀, σR, hred⟩ :=
    blockSwapStandardIntegral_eq_partialBlockSwapScalar_mul_archimedean hD hP₂ Dd hDd hφ hsph
  obtain ⟨σI, hint⟩ := exists_integrable_blockSwapTwistedKernel_of_any F r t hφ
  obtain ⟨σM, hMline⟩ := exists_meromorphic_blockSwapStandardIntegral_of_any F r t hφ
  have hDL := omittedPairDenominator_mul_meromorphicEq_partial (FinitePairLChoice.ofFactorChoice e)
    S hD hP₂ (fun v => dR v 0) (fun v => (dR v 1).map realParameterSystem.dual) (fun v => dC v 0)
    (fun v => (dC v 1).map complexParameterSystem.dual) hΛ hc hL
  have hDnz := nonzeroMeromorphic_omittedPairDenominator (FinitePairLChoice.ofFactorChoice e)
    hD hP₂ (fun v => dR v 0) (fun v => (dR v 1).map realParameterSystem.dual) (fun v => dC v 0)
    (fun v => (dC v 1).map complexParameterSystem.dual) hΛ hc hL
  have hDan := analyticAt_omittedPairDenominator (FinitePairLChoice.ofFactorChoice e)
    S (fun v => dR v 0) (fun v => (dR v 1).map realParameterSystem.dual) (fun v => dC v 0)
    (fun v => (dC v 1).map complexParameterSystem.dual)
  have hEan := analyticAt_and_ne_zero_completedPairEpsilonProduct e S (fun v => dR v 0)
    (fun v => (dR v 1).map realParameterSystem.dual) (fun v => dC v 0)
    (fun v => (dC v 1).map complexParameterSystem.dual) aR aC
  refine ⟨Q₀, Q, cf, P, κ, a₁, hQc, hPc, hreg, κ₀, hκ₀, max σM (max σR (max σI a₁)),
    fun g hg => ?_⟩
  have hgint : ∀ w ∉ S, Oneplace.comp F N w (GeneralLinearGroupPoints.adelicHomeomorph F N g) ∈
      FiniteAdelicGL.localIntegral F N w := hg
  obtain ⟨d, f_fin, Λf, f_inf, hval⟩ :=
    hfac (GeneralLinearGroupPoints.adelicHomeomorph F N g) hgint
  obtain ⟨M, hMm, hMeq⟩ := hMline g
  have hNm := meromorphic_blockSwapGlobalNormalizedValue_of_factorChoice e₀ e₁ D Dd e S hI hA Q₀ Q
    (fun v => (hQc v).1) P hadm μS μ cf κ (GeneralLinearGroupPoints.adelicHomeomorph F N g) Λf
    f_fin f_inf
  have hMσ : ∀ z : ℂ, max σM (max σR (max σI a₁)) < z.re → M z = blockSwapStandardIntegral F r t
      (blockSwapSchemeSection F r t φ) (z • lineParameter F r t) g := fun z hz =>
    hMeq z (lt_of_le_of_lt (le_max_left _ _) hz)
  refine ⟨d, f_fin, Λf, f_inf, M, hMm, hMσ, ?_⟩
  have hMfact : ∀ z : ℂ, max σM (max σR (max σI a₁)) < z.re →
      M z = partialBlockSwapScalar D P₂ hD hP₂ z * ((κ₀ : ℝ) : ℂ) *
        blockSwapArchimedeanIntegral r t S φ z (GeneralLinearGroupPoints.adelicHomeomorph F N g) := by
    intro z hz
    have hz₁ : max σR (max σI a₁) < z.re := lt_of_le_of_lt (le_max_right _ _) hz
    have hzR : σR < z.re := lt_of_le_of_lt (le_max_left _ _) hz₁
    have hzI : σI < z.re :=
      lt_of_le_of_lt (le_max_left _ _) (lt_of_le_of_lt (le_max_right _ _) hz₁)
    rw [hMσ z hz]
    exact hred z hzR g hgint (continuous_blockSwapTwistedKernel hφ z _).measurable
      (hint z hzI g)
  have hAfact : ∀ z : ℂ, max σM (max σR (max σI a₁)) < z.re →
      blockSwapArchimedeanIntegral r t S φ z (GeneralLinearGroupPoints.adelicHomeomorph F N g) =
        blockSwapOmittedScalar
            (omittedPairDenominator (FinitePairLChoice.ofFactorChoice e) S
              (fun v => dR v 0) (fun v => (dR v 1).map realParameterSystem.dual)
              (fun v => dC v 0) (fun v => (dC v 1).map complexParameterSystem.dual))
            (completedPairEpsilonProduct e S
              (fun v => dR v 0) (fun v => (dR v 1).map realParameterSystem.dual)
              (fun v => dC v 0) (fun v => (dC v 1).map complexParameterSystem.dual) aR aC) z *
          blockSwapGlobalNormalizedValue e₀ e₁ D Dd S μS μ Q P cf κ z
            (GeneralLinearGroupPoints.adelicHomeomorph F N g) Λf f_fin f_inf := by
    intro z hz
    have hz₂ : max σI a₁ < z.re :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_le_of_lt (le_max_right _ _) hz)
    exact hval z (lt_of_le_of_lt (le_max_right _ _) hz₂)
      (hint z (lt_of_le_of_lt (le_max_left _ _) hz₂) g)
  exact blockSwapCompletedNormalizedValue_meromorphicEq_of_eq ((κ₀ : ℝ) : ℂ) hL hΛ hDnz
    (fun z => (hDan z).differentiableAt) (fun z => (hEan z).1.differentiableAt)
    (fun z => (hEan z).2) hMm hNm hDL hMfact hAfact

end CompletedGlobal

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- **The completed normalization of the block-swap integral of a cuspidal pair.** Let `D`, `P₂`
and `Dd` be spectral presentations of cuspidal realizations `T`, `T'` and `dualRealization T'`,
unramified outside `S`, with a finite pair factor choice `e`. Assume that the local components of
`Dd` at `S` are irreducible and admissible, that the local factors of `D` and `Dd` at `S` are
admissible and simple, and that `φ` is a section spherical outside `S` with finite slice span.
Then there are place parameters `bR`, `bC` of `T`, `bR'`, `bC'` of `dualRealization T'` and
`esR`, `esC` of `T'`, block models `e₀`, `e₁` of the standard pair blocks and parameters `dR`,
`dC` such that for every meromorphic completed pair L-function `Λ` with archimedean factor
`archimedeanPairProduct bR esR bC esC` and every partial pair L-function `L` of `D` and `P₂` the
conclusion of `blockSwapCompletedNormalizedValue_meromorphicEq_of_isIntegralOutside` holds for the
standard pair blocks, with the completed normalization `standardBlockSwapCompletedNormalizedValue`.
-/
theorem blockSwapCompletedNormalizedValue_meromorphicEq_standard_of_isIntegralOutside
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
    ∃ (bR bR' : RP → List RealBlock) (bC bC' : CP → List ComplexCharacterData)
      (hbC : ∀ v, (bC v).length = r + 1) (hbC' : ∀ v, (bC' v).length = t + 1)
      (esR : RP → List RealBlock) (esC : CP → List ComplexCharacterData)
      (e₀ : ∀ i, (standardPairBlocks bR bR' bC bC' hbC hbC' i (0 : Fin 2)).KFinite ≃ₗ[ℂ]
        T.placeDensityModels.subspace i)
      (e₁ : ∀ i, (standardPairBlocks bR bR' bC bC' hbC hbC' i (1 : Fin 2)).KFinite ≃ₗ[ℂ]
        (dualRealization T').placeDensityModels.subspace i)
      (dR : RP → Fin 2 → List RealBlock) (dC : CP → Fin 2 → List ComplexCharacterData),
      (∀ v, T.realization.HasRealPlaceParameter v (bR v) ∧
        (dualRealization T').realization.HasRealPlaceParameter v (bR' v) ∧
        T'.realization.HasRealPlaceParameter v (esR v)) ∧
      (∀ v, T.realization.HasComplexPlaceParameter v (bC v) ∧
        (dualRealization T').realization.HasComplexPlaceParameter v (bC' v) ∧
        T'.realization.HasComplexPlaceParameter v (esC v)) ∧
      (∀ i, IsBlockModel T.placeDensityModels i
        (standardPairBlocks bR bR' bC bC' hbC hbC' i (0 : Fin 2)) (e₀ i)) ∧
      (∀ i, IsBlockModel (dualRealization T').placeDensityModels i
        (standardPairBlocks bR bR' bC bC' hbC hbC' i (1 : Fin 2)) (e₁ i)) ∧
      ∀ {Λ L : ℂ → ℂ}, Meromorphic Λ →
        (FinitePairLChoice.ofFactorChoice e).IsCompletedLFunction
          (archimedeanPairProduct bR esR bC esC) Λ →
        IsPartialPairLFunction D P₂ hD hP₂ L →
        ∃ (P₀ : ∀ i, MeromorphicFamily
            (B' := NormalizedIntertwining.permutedShape (blockShape r t) LocalJacquet.swapBlocks)
            (standardPairBlocks bR bR' bC bC' hbC hbC' i)
            (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks
              (standardPairBlocks bR bR' bC bC' hbC hbC' i)) id
            (NormalizedIntertwining.permutedParameter (B := blockShape r t)
              LocalJacquet.swapBlocks))
          (Q₀ Q : ∀ v : S, FinFamily v.1) (cf : S → ℂ)
          (P : ∀ i, MeromorphicFamily
            (B' := NormalizedIntertwining.permutedShape (blockShape r t) LocalJacquet.swapBlocks)
            (standardPairBlocks bR bR' bC bC' hbC hbC' i)
            (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks
              (standardPairBlocks bR bR' bC bC' hbC hbC' i)) id
            (NormalizedIntertwining.permutedParameter (B := blockShape r t)
              LocalJacquet.swapBlocks))
          (κ : Index F → ℝ≥0) (a₁ : ℝ),
          (∀ v : S, (letI := (padicField v.1).canonicalTopologicalData.topology;
              Langlands.NormalizedIntertwining.IsNormalizedPresentationWith.{u, u} (padicField v.1)
                (e.additive v.1) ⟨e.measure v.1, e.measure_spec v.1⟩ (Equiv.swap (0 : Fin 2) 1)
                (twoBlocks v.1) (fun _ _ => e.lPolynomial v.1) (fun _ _ => e.epsilon v.1)
                (Q₀ v) (Q v)) ∧ cf v ≠ 0) ∧
          (∀ i, IsNormalizedPresentationWith (standardPlaceSystem i) (standardPlaceUnits aR aC i)
              (B := blockShape r t) LocalJacquet.swapBlocks
              (standardPairBlocks bR bR' bC bC' hbC hbC' i) (standardPlaceParams dR dC i)
              (P₀ i) (P i) ∧
            0 < κ i ∧ (μ i).measure =
              κ i • ((standardPlaceSystem i).selfDualMeasure
                (standardPlaceUnits aR aC i)).measure) ∧
          (∀ s : ℂ, a₁ < s.re →
            (∀ v : S, (Q v).IsRegularAt
              (Langlands.NormalizedIntertwining.balancedTwoBlockParameter s)) ∧
            ∀ i, (P i).IsRegularAt (placeParameter r t s)) ∧
          ∃ κ₀ : ℝ≥0, κ₀ ≠ 0 ∧ ∃ σ : ℝ, ∀ g : AdelicGroupPoints F GLG,
          IsIntegralOutside S (GeneralLinearGroupPoints.adelicHomeomorph F N g) →
            ∃ (d : ℕ) (f_fin : Fin d → ∀ v : S,
                (padicData v.1).ShahidiSourceSpace hm hn 0 (π₁ v.1) (π₂ v.1))
              (Λf : Fin d → (⨂[ℂ] v : S, PairSpace D Dd v.1) →ₗ[ℂ]
                PairFinite T (dualRealization T'))
              (f_inf : Fin d → ∀ i, inducedKFinite (standardPairBlocks bR bR' bC bC' hbC hbC' i)
                (placeParameter r t 0)) (M : ℂ → ℂ),
              Meromorphic M ∧
              (∀ z : ℂ, σ < z.re → M z = blockSwapStandardIntegral F r t
                (blockSwapSchemeSection F r t φ) (z • lineParameter F r t) g) ∧
              MeromorphicEq (standardBlockSwapCompletedNormalizedValue e S dR dC aR aC M Λ)
                (fun z => ((κ₀ : ℝ) : ℂ) * blockSwapGlobalNormalizedValue e₀ e₁ D Dd S μS μ Q P cf
                  κ z (GeneralLinearGroupPoints.adelicHomeomorph F N g) Λf f_fin f_inf) := by
  obtain ⟨bR, bR', bC, bC', hbC, hbC', esR, esC, e₀, e₁, dR, dC, P₀, P', hparR, hparC, he₀, he₁,
    hirr, hadm, hP, hprod⟩ := exists_standardBlockSwapArchimedeanData T T' aR aC
  refine ⟨bR, bR', bC, bC', hbC, hbC', esR, esC, e₀, e₁, dR, dC, hparR, hparC, he₀, he₁,
    fun {Λ L} hΛ hc hL => ?_⟩
  have hJ := jointBlockSwapFlatFactorization e₀ e₁ D Dd S hφ hspan he₀ he₁ hirr hπ₁ hπ₁simple hπ₂
    hπ₂simple μS μ
  have hc' : (FinitePairLChoice.ofFactorChoice e).IsCompletedLFunction
      (archimedeanPairProduct (fun v => dR v 0) (fun v => (dR v 1).map realParameterSystem.dual)
        (fun v => dC v 0) (fun v => (dC v 1).map complexParameterSystem.dual)) Λ := by
    rw [hprod]
    exact hc
  obtain ⟨Q₀, Q, cf, P, κ, a₁, hQc, hPc, hreg, hrest⟩ :=
    blockSwapCompletedNormalizedValue_meromorphicEq_of_isIntegralOutside D Dd e₀ e₁ e S hD hP₂ hDd
      hI hA hφ hsph μS hμS μ hJ dR dC aR aC hP hadm hΛ hc' hL
  exact ⟨P₀, Q₀, Q, cf, P, κ, a₁, hQc, hPc, hreg, hrest⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- **Holomorphy of the completed normalization on the closed right half-plane.** Under the
hypotheses of `blockSwapCompletedNormalizedValue_meromorphicEq_standard_of_isIntegralOutside`,
together with the local holomorphy inputs `BlockSwapLocalHolomorphyInputs` and unitary central
characters of `T` and `dualRealization T'`, the data of that theorem can be chosen so that, in
addition to its conclusion, the completed normalization `standardBlockSwapCompletedNormalizedValue e
S dR dC aR aC M Λ` of the block-swap integral `M` has only removable singularities on `0 ≤ Re z`. -/
theorem blockSwapCompletedNormalizedValue_removableSingularities_standard_of_isIntegralOutside
    (hloc : BlockSwapLocalHolomorphyInputs.{u})
    (hT : HasUnitaryCentralCharacter T) (hT' : HasUnitaryCentralCharacter (dualRealization T'))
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
    ∃ (bR bR' : RP → List RealBlock) (bC bC' : CP → List ComplexCharacterData)
      (hbC : ∀ v, (bC v).length = r + 1) (hbC' : ∀ v, (bC' v).length = t + 1)
      (esR : RP → List RealBlock) (esC : CP → List ComplexCharacterData)
      (e₀ : ∀ i, (standardPairBlocks bR bR' bC bC' hbC hbC' i (0 : Fin 2)).KFinite ≃ₗ[ℂ]
        T.placeDensityModels.subspace i)
      (e₁ : ∀ i, (standardPairBlocks bR bR' bC bC' hbC hbC' i (1 : Fin 2)).KFinite ≃ₗ[ℂ]
        (dualRealization T').placeDensityModels.subspace i)
      (dR : RP → Fin 2 → List RealBlock) (dC : CP → Fin 2 → List ComplexCharacterData),
      (∀ v, T.realization.HasRealPlaceParameter v (bR v) ∧
        (dualRealization T').realization.HasRealPlaceParameter v (bR' v) ∧
        T'.realization.HasRealPlaceParameter v (esR v)) ∧
      (∀ v, T.realization.HasComplexPlaceParameter v (bC v) ∧
        (dualRealization T').realization.HasComplexPlaceParameter v (bC' v) ∧
        T'.realization.HasComplexPlaceParameter v (esC v)) ∧
      (∀ i, IsBlockModel T.placeDensityModels i
        (standardPairBlocks bR bR' bC bC' hbC hbC' i (0 : Fin 2)) (e₀ i)) ∧
      (∀ i, IsBlockModel (dualRealization T').placeDensityModels i
        (standardPairBlocks bR bR' bC bC' hbC hbC' i (1 : Fin 2)) (e₁ i)) ∧
      ∀ {Λ L : ℂ → ℂ}, Meromorphic Λ →
        (FinitePairLChoice.ofFactorChoice e).IsCompletedLFunction
          (archimedeanPairProduct bR esR bC esC) Λ →
        IsPartialPairLFunction D P₂ hD hP₂ L →
        ∃ (P₀ : ∀ i, MeromorphicFamily
            (B' := NormalizedIntertwining.permutedShape (blockShape r t) LocalJacquet.swapBlocks)
            (standardPairBlocks bR bR' bC bC' hbC hbC' i)
            (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks
              (standardPairBlocks bR bR' bC bC' hbC hbC' i)) id
            (NormalizedIntertwining.permutedParameter (B := blockShape r t)
              LocalJacquet.swapBlocks))
          (Q₀ Q : ∀ v : S, FinFamily v.1) (cf : S → ℂ)
          (P : ∀ i, MeromorphicFamily
            (B' := NormalizedIntertwining.permutedShape (blockShape r t) LocalJacquet.swapBlocks)
            (standardPairBlocks bR bR' bC bC' hbC hbC' i)
            (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks
              (standardPairBlocks bR bR' bC bC' hbC hbC' i)) id
            (NormalizedIntertwining.permutedParameter (B := blockShape r t)
              LocalJacquet.swapBlocks))
          (κ : Index F → ℝ≥0) (a₁ : ℝ),
          (∀ v : S, (letI := (padicField v.1).canonicalTopologicalData.topology;
              Langlands.NormalizedIntertwining.IsNormalizedPresentationWith.{u, u} (padicField v.1)
                (e.additive v.1) ⟨e.measure v.1, e.measure_spec v.1⟩ (Equiv.swap (0 : Fin 2) 1)
                (twoBlocks v.1) (fun _ _ => e.lPolynomial v.1) (fun _ _ => e.epsilon v.1)
                (Q₀ v) (Q v)) ∧ cf v ≠ 0) ∧
          (∀ i, IsNormalizedPresentationWith (standardPlaceSystem i) (standardPlaceUnits aR aC i)
              (B := blockShape r t) LocalJacquet.swapBlocks
              (standardPairBlocks bR bR' bC bC' hbC hbC' i) (standardPlaceParams dR dC i)
              (P₀ i) (P i) ∧
            0 < κ i ∧ (μ i).measure =
              κ i • ((standardPlaceSystem i).selfDualMeasure
                (standardPlaceUnits aR aC i)).measure) ∧
          (∀ s : ℂ, a₁ < s.re →
            (∀ v : S, (Q v).IsRegularAt
              (Langlands.NormalizedIntertwining.balancedTwoBlockParameter s)) ∧
            ∀ i, (P i).IsRegularAt (placeParameter r t s)) ∧
          ∃ κ₀ : ℝ≥0, κ₀ ≠ 0 ∧ ∃ σ : ℝ, ∀ g : AdelicGroupPoints F GLG,
          IsIntegralOutside S (GeneralLinearGroupPoints.adelicHomeomorph F N g) →
            ∃ (d : ℕ) (f_fin : Fin d → ∀ v : S,
                (padicData v.1).ShahidiSourceSpace hm hn 0 (π₁ v.1) (π₂ v.1))
              (Λf : Fin d → (⨂[ℂ] v : S, PairSpace D Dd v.1) →ₗ[ℂ]
                PairFinite T (dualRealization T'))
              (f_inf : Fin d → ∀ i, inducedKFinite (standardPairBlocks bR bR' bC bC' hbC hbC' i)
                (placeParameter r t 0)) (M : ℂ → ℂ),
              Meromorphic M ∧
              (∀ z : ℂ, σ < z.re → M z = blockSwapStandardIntegral F r t
                (blockSwapSchemeSection F r t φ) (z • lineParameter F r t) g) ∧
              MeromorphicEq (standardBlockSwapCompletedNormalizedValue e S dR dC aR aC M Λ)
                (fun z => ((κ₀ : ℝ) : ℂ) * blockSwapGlobalNormalizedValue e₀ e₁ D Dd S μS μ Q P cf
                  κ z (GeneralLinearGroupPoints.adelicHomeomorph F N g) Λf f_fin f_inf) ∧
              HasRemovableSingularitiesOnClosedRightHalfPlane
                (standardBlockSwapCompletedNormalizedValue e S dR dC aR aC M Λ) := by
  obtain ⟨bR, bR', bC, bC', hbC, hbC', esR, esC, e₀, e₁, dR, dC, hparR, hparC, he₀, he₁, hrest⟩ :=
    blockSwapCompletedNormalizedValue_meromorphicEq_standard_of_isIntegralOutside D Dd e S hD hP₂
      hDd hI hA hφ hsph hspan hπ₁ hπ₁simple hπ₂ hπ₂simple μS hμS μ aR aC
  refine ⟨bR, bR', bC, bC', hbC, hbC', esR, esC, e₀, e₁, dR, dC, hparR, hparC, he₀, he₁,
    fun {Λ L} hΛ hc hL => ?_⟩
  obtain ⟨P₀, Q₀, Q, cf, P, κ, a₁, hQc, hPc, hreg, κ₀, hκ₀, σ, hM⟩ := hrest hΛ hc hL
  refine ⟨P₀, Q₀, Q, cf, P, κ, a₁, hQc, hPc, hreg, κ₀, hκ₀, σ, fun g hg => ?_⟩
  obtain ⟨d, f_fin, Λf, f_inf, M, hMm, hMint, hEq⟩ := hM g hg
  refine ⟨d, f_fin, Λf, f_inf, M, hMm, hMint, hEq, fun z₀ hz₀ => ?_⟩
  obtain ⟨G, hG, hNG⟩ := exists_analyticAt_eventuallyEq_standardBlockSwapGlobalNormalizedValue
    D Dd hloc hT hT' (fun v => ⟨(hparR v).1, (hparR v).2.1⟩) (fun v => ⟨(hparC v).1, (hparC v).2.1⟩)
    e₀ e₁ S (fun v => (h v.1).1) (fun v => (h v.1).2) hI hA
    (fun v => e.additive v.1) (fun v => ⟨e.measure v.1, e.measure_spec v.1⟩)
    (fun v _ _ => e.lPolynomial v.1) (fun v _ _ => e.epsilon v.1) Q₀ Q (fun v => (hQc v).1)
    P (standardPlaceUnits aR aC) (fun i => (hPc i).1.isNormalizedPresentation)
    μS μ cf κ (GeneralLinearGroupPoints.adelicHomeomorph F N g) Λf f_fin f_inf z₀ hz₀
  refine ⟨fun z => ((κ₀ : ℝ) : ℂ) * G z, analyticAt_const.mul hG, ?_⟩
  filter_upwards [hEq z₀, hNG] with z h1 h2
  exact h1.trans (congrArg (fun w => ((κ₀ : ℝ) : ℂ) * w) h2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- **Poles of the block-swap integral of a cuspidal pair on the closed right half-plane.** Let `T`,
`T'` be cuspidal realizations trivial on the split components of their centres, with
`dualRealization T'` of unitary central character, and assume the local holomorphy inputs
`BlockSwapLocalHolomorphyInputs`. Under the hypotheses of
`blockSwapCompletedNormalizedValue_removableSingularities_standard_of_isIntegralOutside` on the
presentations, the finite set `S`, the section `φ` and the measures, there is `σ` such that for
every adelic point `g` integral outside `S` some meromorphic `M`, equal to the block-swap integral
of `φ` at `g` on `σ < Re z`, is holomorphic on `0 ≤ Re z` off `z = 1` and has at most a simple pole
at `1`; a pole at `1` only occurs if `r = t` and `T` realizes the contragredient of `T'`. -/
theorem blockSwapIntegral_hasRightHalfPlanePoleProfile_of_isIntegralOutside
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
    ∃ σ : ℝ, ∀ g : AdelicGroupPoints F GLG,
      IsIntegralOutside S (GeneralLinearGroupPoints.adelicHomeomorph F N g) →
      ∃ M : ℂ → ℂ, Meromorphic M ∧
      (∀ z : ℂ, σ < z.re → M z = blockSwapStandardIntegral F r t
        (blockSwapSchemeSection F r t φ) (z • lineParameter F r t) g) ∧
      HasRightHalfPlanePoleProfile M
        (∃ hrt : r = t, OperatorRealization.IsContragredientOf (n := t + 1)
          (hrt ▸ T.realization) T'.realization) := by
  have hT : HasUnitaryCentralCharacter T := cuspidalSplitCentreUnitaryCentralCharacter F r T hsT
  obtain ⟨bR, bR', bC, bC', hbC, hbC', esR, esC, e₀, e₁, dR, dC, hparR, hparC, he₀, he₁, hrest⟩ :=
    blockSwapCompletedNormalizedValue_removableSingularities_standard_of_isIntegralOutside D Dd hloc
      hT hT' e S hD hP₂ hDd hI hA hφ hsph hspan hπ₁ hπ₁simple hπ₂ hπ₂simple μS hμS μ aR aC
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

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- **Residue of the block-swap integral at `z = 1`.** Under the hypotheses of
`blockSwapCompletedNormalizedValue_removableSingularities_standard_of_isIntegralOutside`, with the
unitarity of the central character of `T` replaced by triviality of `T` and `T'` on the split
components of their centres, its conclusion holds with one more innermost conjunct: if `r = t` and
`T` realizes the contragredient of `T'`, then `(z - 1) M(z)` tends, as `z → 1`, to `c` times the
value at `1` of the normal form of the completed normalization `M / r`, for some `c ≠ 0`. -/
theorem blockSwapIntegral_residue_at_one_of_isIntegralOutside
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
    ∃ (bR bR' : RP → List RealBlock) (bC bC' : CP → List ComplexCharacterData)
      (hbC : ∀ v, (bC v).length = r + 1) (hbC' : ∀ v, (bC' v).length = t + 1)
      (esR : RP → List RealBlock) (esC : CP → List ComplexCharacterData)
      (e₀ : ∀ i, (standardPairBlocks bR bR' bC bC' hbC hbC' i (0 : Fin 2)).KFinite ≃ₗ[ℂ]
        T.placeDensityModels.subspace i)
      (e₁ : ∀ i, (standardPairBlocks bR bR' bC bC' hbC hbC' i (1 : Fin 2)).KFinite ≃ₗ[ℂ]
        (dualRealization T').placeDensityModels.subspace i)
      (dR : RP → Fin 2 → List RealBlock) (dC : CP → Fin 2 → List ComplexCharacterData),
      (∀ v, T.realization.HasRealPlaceParameter v (bR v) ∧
        (dualRealization T').realization.HasRealPlaceParameter v (bR' v) ∧
        T'.realization.HasRealPlaceParameter v (esR v)) ∧
      (∀ v, T.realization.HasComplexPlaceParameter v (bC v) ∧
        (dualRealization T').realization.HasComplexPlaceParameter v (bC' v) ∧
        T'.realization.HasComplexPlaceParameter v (esC v)) ∧
      (∀ i, IsBlockModel T.placeDensityModels i
        (standardPairBlocks bR bR' bC bC' hbC hbC' i (0 : Fin 2)) (e₀ i)) ∧
      (∀ i, IsBlockModel (dualRealization T').placeDensityModels i
        (standardPairBlocks bR bR' bC bC' hbC hbC' i (1 : Fin 2)) (e₁ i)) ∧
      ∀ {Λ L : ℂ → ℂ}, Meromorphic Λ →
        (FinitePairLChoice.ofFactorChoice e).IsCompletedLFunction
          (archimedeanPairProduct bR esR bC esC) Λ →
        IsPartialPairLFunction D P₂ hD hP₂ L →
        ∃ (P₀ : ∀ i, MeromorphicFamily
            (B' := NormalizedIntertwining.permutedShape (blockShape r t) LocalJacquet.swapBlocks)
            (standardPairBlocks bR bR' bC bC' hbC hbC' i)
            (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks
              (standardPairBlocks bR bR' bC bC' hbC hbC' i)) id
            (NormalizedIntertwining.permutedParameter (B := blockShape r t)
              LocalJacquet.swapBlocks))
          (Q₀ Q : ∀ v : S, FinFamily v.1) (cf : S → ℂ)
          (P : ∀ i, MeromorphicFamily
            (B' := NormalizedIntertwining.permutedShape (blockShape r t) LocalJacquet.swapBlocks)
            (standardPairBlocks bR bR' bC bC' hbC hbC' i)
            (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks
              (standardPairBlocks bR bR' bC bC' hbC hbC' i)) id
            (NormalizedIntertwining.permutedParameter (B := blockShape r t)
              LocalJacquet.swapBlocks))
          (κ : Index F → ℝ≥0) (a₁ : ℝ),
          (∀ v : S, (letI := (padicField v.1).canonicalTopologicalData.topology;
              Langlands.NormalizedIntertwining.IsNormalizedPresentationWith.{u, u} (padicField v.1)
                (e.additive v.1) ⟨e.measure v.1, e.measure_spec v.1⟩ (Equiv.swap (0 : Fin 2) 1)
                (twoBlocks v.1) (fun _ _ => e.lPolynomial v.1) (fun _ _ => e.epsilon v.1)
                (Q₀ v) (Q v)) ∧ cf v ≠ 0) ∧
          (∀ i, IsNormalizedPresentationWith (standardPlaceSystem i) (standardPlaceUnits aR aC i)
              (B := blockShape r t) LocalJacquet.swapBlocks
              (standardPairBlocks bR bR' bC bC' hbC hbC' i) (standardPlaceParams dR dC i)
              (P₀ i) (P i) ∧
            0 < κ i ∧ (μ i).measure =
              κ i • ((standardPlaceSystem i).selfDualMeasure
                (standardPlaceUnits aR aC i)).measure) ∧
          (∀ s : ℂ, a₁ < s.re →
            (∀ v : S, (Q v).IsRegularAt
              (Langlands.NormalizedIntertwining.balancedTwoBlockParameter s)) ∧
            ∀ i, (P i).IsRegularAt (placeParameter r t s)) ∧
          ∃ κ₀ : ℝ≥0, κ₀ ≠ 0 ∧ ∃ σ : ℝ, ∀ g : AdelicGroupPoints F GLG,
          IsIntegralOutside S (GeneralLinearGroupPoints.adelicHomeomorph F N g) →
            ∃ (d : ℕ) (f_fin : Fin d → ∀ v : S,
                (padicData v.1).ShahidiSourceSpace hm hn 0 (π₁ v.1) (π₂ v.1))
              (Λf : Fin d → (⨂[ℂ] v : S, PairSpace D Dd v.1) →ₗ[ℂ]
                PairFinite T (dualRealization T'))
              (f_inf : Fin d → ∀ i, inducedKFinite (standardPairBlocks bR bR' bC bC' hbC hbC' i)
                (placeParameter r t 0)) (M : ℂ → ℂ),
              Meromorphic M ∧
              (∀ z : ℂ, σ < z.re → M z = blockSwapStandardIntegral F r t
                (blockSwapSchemeSection F r t φ) (z • lineParameter F r t) g) ∧
              MeromorphicEq (standardBlockSwapCompletedNormalizedValue e S dR dC aR aC M Λ)
                (fun z => ((κ₀ : ℝ) : ℂ) * blockSwapGlobalNormalizedValue e₀ e₁ D Dd S μS μ Q P cf
                  κ z (GeneralLinearGroupPoints.adelicHomeomorph F N g) Λf f_fin f_inf) ∧
              HasRemovableSingularitiesOnClosedRightHalfPlane
                (standardBlockSwapCompletedNormalizedValue e S dR dC aR aC M Λ) ∧
              ((∃ hrt : r = t, OperatorRealization.IsContragredientOf (n := t + 1)
                  (hrt ▸ T.realization) T'.realization) →
                ∃ c : ℂ, c ≠ 0 ∧ HasResidueAt M 1 (c * toMeromorphicNFOn
                  (standardBlockSwapCompletedNormalizedValue e S dR dC aR aC M Λ) Set.univ 1)) := by
  have hT : HasUnitaryCentralCharacter T := cuspidalSplitCentreUnitaryCentralCharacter F r T hsT
  obtain ⟨bR, bR', bC, bC', hbC, hbC', esR, esC, e₀, e₁, dR, dC, hparR, hparC, he₀, he₁, hrest⟩ :=
    blockSwapCompletedNormalizedValue_removableSingularities_standard_of_isIntegralOutside D Dd hloc
      hT hT' e S hD hP₂ hDd hI hA hφ hsph hspan hπ₁ hπ₁simple hπ₂ hπ₂simple μS hμS μ aR aC
  refine ⟨bR, bR', bC, bC', hbC, hbC', esR, esC, e₀, e₁, dR, dC, hparR, hparC, he₀, he₁,
    fun {Λ L} hΛ hc hL => ?_⟩
  obtain ⟨P₀, Q₀, Q, cf, P, κ, a₁, hQc, hPc, hreg, κ₀, hκ₀, σ, hM⟩ := hrest hΛ hc hL
  refine ⟨P₀, Q₀, Q, cf, P, κ, a₁, hQc, hPc, hreg, κ₀, hκ₀, σ, fun g hg => ?_⟩
  obtain ⟨d, f_fin, Λf, f_inf, M, hMm, hMint, hEq, hrem⟩ := hM g hg
  refine ⟨d, f_fin, Λf, f_inf, M, hMm, hMint, hEq, hrem, fun hcond => ?_⟩
  -- the pole profile of a completed L-function of the pair, transferred to `Λ`
  obtain ⟨-, hΛexists⟩ := cuspidalPairPole.{u, u} F r t T T' hsT hsT' D P₂ h h₂
  obtain ⟨Λ₀, hΛ₀c, hprof, -⟩ := hΛexists (FinitePairLChoice.ofFactorChoice e) bR esR
    (fun v => (hparR v).1) (fun v => (hparR v).2.2) bC esC (fun v => (hparC v).1)
    (fun v => (hparC v).2.2)
  have hΛΛ₀ : MeromorphicEq Λ Λ₀ := by
    obtain ⟨σ₁, hσ₁⟩ := hc
    obtain ⟨σ₂, hσ₂⟩ := hΛ₀c
    refine FunctionalEquationComparison.eq_on_halfplane_meromorphicEq (σ := max σ₁ σ₂) hΛ
      hprof.meromorphic fun s hs => ?_
    obtain ⟨-, a, ha, heqa⟩ := hσ₁ s ((le_max_left _ _).trans_lt hs)
    obtain ⟨-, b, hb, heqb⟩ := hσ₂ s ((le_max_right _ _).trans_lt hs)
    rw [heqa, heqb, ha.unique hb]
    rfl
  have h1 : meromorphicOrderAt Λ 1 = ((-1 : ℤ) : WithTop ℤ) := by
    rw [meromorphicOrderAt_congr (hΛΛ₀ 1)]
    obtain ⟨-, hge, hiff⟩ := hprof.2 1 (by simp)
    have hlt := hiff.mpr hcond
    obtain ⟨m, hmΛ⟩ := WithTop.ne_top_iff_exists.mp hlt.ne_top
    rw [← hmΛ] at hge hlt ⊢
    have hge' : (-1 : ℤ) ≤ m := WithTop.coe_le_coe.mp hge
    have hlt' : m < 0 := WithTop.coe_lt_coe.mp hlt
    have : m = -1 := by omega
    rw [this]
  have h2 : meromorphicOrderAt Λ 2 = 0 := by
    rw [meromorphicOrderAt_congr (hΛΛ₀ 2)]
    obtain ⟨ha, hne⟩ := completedPair_analyticAt_and_ne_zero_of_one_lt_re hsT hsT'
      (FinitePairLChoice.ofFactorChoice e) bR esR bC esC hprof hΛ₀c
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)
    exact ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hne
  obtain ⟨G, hG, hGeq⟩ := hrem 1 (by norm_num)
  have hGval : toMeromorphicNFOn
      (standardBlockSwapCompletedNormalizedValue e S dR dC aR aC M Λ) Set.univ 1 = G 1 := by
    have hf : Meromorphic (standardBlockSwapCompletedNormalizedValue e S dR dC aR aC M Λ) :=
      hMm.fun_div (meromorphicOn_univ.mp (meromorphicNFOn_toMeromorphicNFOn _ _).meromorphicOn)
    exact ((toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds (meromorphicOn_univ.mpr hf)
      (Set.mem_univ 1)).trans ((toMeromorphicNFAt_eventuallyEq_nhds_congr hGeq).trans
        (Filter.EventuallyEq.of_eq (toMeromorphicNFAt_eq_self.mpr hG.meromorphicNFAt)))).eq_of_nhds
  rw [hGval]
  exact exists_tendsto_sub_one_mul_of_eventuallyEq_analyticAt hΛ h1 h2
    (analyticAt_and_ne_zero_completedPairEpsilonProduct e S (fun v => dR v 0)
      (fun v => (dR v 1).map realParameterSystem.dual) (fun v => dC v 0)
      (fun v => (dC v 1).map complexParameterSystem.dual) aR aC) hG hGeq

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- **Poles of every continuation of the block-swap integral on the closed right half-plane.**
Under the hypotheses of `blockSwapIntegral_hasRightHalfPlanePoleProfile_of_isIntegralOutside`,
for every adelic point `g` integral outside `S`, every `σ` and every continuation `M` of the
block-swap integral of `φ` at `g` on `σ < Re z`, `M` is holomorphic on `0 ≤ Re z` off `z = 1` and
has at most a simple pole at `1`; a pole at `1` only occurs if `r = t` and `T` realizes the
contragredient of `T'`. -/
theorem blockSwapIntegral_hasRightHalfPlanePoleProfile_of_isBlockSwapLineContinuationAt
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
    ∀ g : AdelicGroupPoints F GLG,
      IsIntegralOutside S (GeneralLinearGroupPoints.adelicHomeomorph F N g) →
      ∀ (σ : ℝ) (M : ℂ → ℂ), IsBlockSwapLineContinuationAt F r t φ σ g M →
      HasRightHalfPlanePoleProfile M
        (∃ hrt : r = t, OperatorRealization.IsContragredientOf (n := t + 1)
          (hrt ▸ T.realization) T'.realization) := by
  obtain ⟨σ₀, hprof⟩ := blockSwapIntegral_hasRightHalfPlanePoleProfile_of_isIntegralOutside D Dd
    hloc hsT hsT' hT' e S hD hP₂ hDd hI hA hφ hsph hspan hπ₁ hπ₁simple hπ₂ hπ₂simple μS hμS μ aR aC
  intro g hg σ M hM
  obtain ⟨M₀, hM₀m, hM₀int, hM₀⟩ := hprof g hg
  have hcont : IsBlockSwapLineContinuationAt F r t φ σ₀ g M₀ := ⟨hM₀m, hM₀int⟩
  exact hM₀.of_meromorphicEq (hcont.meromorphicEq hM)

end Langlands.Global.CuspidalPairEisenstein
