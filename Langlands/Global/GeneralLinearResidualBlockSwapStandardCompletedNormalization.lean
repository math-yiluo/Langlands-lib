import Langlands.Global.GeneralLinearResidualBlockSwapCompletedGlobalNormalization
import Langlands.Global.GeneralLinearResidualBlockSwapStandardArchimedeanData

/-! # The completed normalization of the block-swap integral of a cuspidal pair

The completed normalization of the two-block swap intertwining integral
(`blockSwapCompletedNormalizedValue_meromorphicEq`) for the standard archimedean blocks of the
place parameters of a pair of cuspidal realizations (`exists_standardBlockSwapArchimedeanData`),
with the flat factorization supplied by `jointBlockSwapFlatFactorization`. See the paired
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

/-- The completed normalization `M / r` of a function `M` for the block swap, where the
rank-one normalizing scalar `r` is built from `Λ` and the completed epsilon product of the finite
factor choice `e` on `S` and of the archimedean presentation parameters `dR`, `dC`, the parameters
of the second block being dualized. -/
def standardBlockSwapCompletedNormalizedValue {P₁ : CuspidalSpectralPresentation.{u, u} T}
    {h : HasIrreducibleAdmissibleComponents P₁}
    {h₂ : HasIrreducibleAdmissibleComponents P₂}
    {hd : HasIrreducibleAdmissibleComponents Pd}
    {hd₂ : HasIrreducibleAdmissibleComponents Pd₂}
    (e : FinitePairFactorChoice ψ P₁ P₂ Pd Pd₂ h h₂ hd hd₂) (S : Finset (FinitePlace F))
    (dR : RP → Fin 2 → List RealBlock) (dC : CP → Fin 2 → List ComplexCharacterData)
    (aR : RP → ℝˣ) (aC : CP → ℂˣ) (M Λ : ℂ → ℂ) : ℂ → ℂ :=
  blockSwapCompletedNormalizedValue M Λ
    (completedPairEpsilonProduct e S (fun v => dR v 0)
      (fun v => (dR v 1).map realParameterSystem.dual) (fun v => dC v 0)
      (fun v => (dC v 1).map complexParameterSystem.dual) aR aC)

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
conclusion of `blockSwapCompletedNormalizedValue_meromorphicEq` holds for the standard pair
blocks, with the completed normalization `standardBlockSwapCompletedNormalizedValue`. -/
theorem blockSwapCompletedNormalizedValue_meromorphicEq_standard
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
          ∃ κ₀ : ℝ≥0, κ₀ ≠ 0 ∧ ∃ σ : ℝ, ∀ g ∈ standardCompactPoints F N,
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
    blockSwapCompletedNormalizedValue_meromorphicEq e₀ e₁ D Dd e S hD hP₂ hDd hI hA hφ hsph μS
      hμS μ hJ dR dC aR aC hP hadm hΛ hc' hL
  exact ⟨P₀, Q₀, Q, cf, P, κ, a₁, hQc, hPc, hreg, hrest⟩

end Langlands.Global.CuspidalPairEisenstein
