import Langlands.Global.GeneralLinearResidualBlockSwapStandardCompletedNormalization
import Langlands.Global.GeneralLinearResidualBlockSwapLocalNormalizedHolomorphy

/-! # Holomorphy of the completed normalized block swap on the closed right half-plane

For the standard archimedean blocks of the place parameters of a pair of cuspidal realizations,
the global normalized block-swap value, and hence the completed normalization `M / r` of the
block-swap integral, has only removable singularities on `0 ≤ Re z`, under the local holomorphy
inputs `BlockSwapLocalHolomorphyInputs`. See the paired Markdown. -/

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

/-- **Removable singularities of the global normalized value at the standard blocks.** Let `D`
and `Dd` present cuspidal realizations `T` and `dualRealization T'` with unitary central
characters, with irreducible admissible local components at the places of `S`, and let the
archimedean blocks be the standard pair blocks of place parameters `bR`, `bC` of `T` and `bR'`,
`bC'` of `dualRealization T'`. Under `BlockSwapLocalHolomorphyInputs`, for every normalized
presentation system `(Q, P)` the global normalized value agrees, on a punctured neighbourhood of
any `z₀` with `0 ≤ Re z₀`, with a function analytic at `z₀`. -/
theorem exists_analyticAt_eventuallyEq_standardBlockSwapGlobalNormalizedValue
    (hloc : BlockSwapLocalHolomorphyInputs.{u})
    (hT : HasUnitaryCentralCharacter T) (hT' : HasUnitaryCentralCharacter (dualRealization T'))
    {bR bR' : RP → List RealBlock} {bC bC' : CP → List ComplexCharacterData}
    {hbC : ∀ v, (bC v).length = r + 1} {hbC' : ∀ v, (bC' v).length = t + 1}
    (hR : ∀ v, T.realization.HasRealPlaceParameter v (bR v) ∧
      (dualRealization T').realization.HasRealPlaceParameter v (bR' v))
    (hC : ∀ v, T.realization.HasComplexPlaceParameter v (bC v) ∧
      (dualRealization T').realization.HasComplexPlaceParameter v (bC' v))
    (e₀ : ∀ i, (standardPairBlocks bR bR' bC bC' hbC hbC' i (0 : Fin 2)).KFinite ≃ₗ[ℂ]
      T.placeDensityModels.subspace i)
    (e₁ : ∀ i, (standardPairBlocks bR bR' bC bC' hbC hbC' i (1 : Fin 2)).KFinite ≃ₗ[ℂ]
      (dualRealization T').placeDensityModels.subspace i)
    (S : Finset (FinitePlace F))
    (hI₀ : ∀ v : S, (D.localComponent v.1).IsIrreducible)
    (hA₀ : ∀ v : S, (D.localComponent v.1).IsAdmissible)
    (hI₁ : ∀ v : S, (Dd.localComponent v.1).IsIrreducible)
    (hA₁ : ∀ v : S, (Dd.localComponent v.1).IsAdmissible)
    (ψv : ∀ v : S, letI := (padicData v.1).topology
      UnitaryAdditiveCharacter (padicField v.1).Carrier)
    (ν : ∀ v : S, LocalFactor.PadicAbelian.SelfDualHaar (padicData v.1) (ψv v))
    (L : S → Fin 2 → Fin 2 → Polynomial ℂ) (ε : S → Fin 2 → Fin 2 → ℂˣ × ℤ)
    (Q₀ Q : ∀ v : S, FinFamily v.1)
    (hQ : IsFiniteBlockSwapNormalizedPresentation D Dd S ψv ν L ε Q₀ Q)
    (P : ∀ i, MeromorphicFamily
      (B' := NormalizedIntertwining.permutedShape (blockShape r t) LocalJacquet.swapBlocks)
      (standardPairBlocks bR bR' bC bC' hbC hbC' i)
      (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks
        (standardPairBlocks bR bR' bC bC' hbC hbC' i)) id
      (NormalizedIntertwining.permutedParameter (B := blockShape r t) LocalJacquet.swapBlocks))
    (a : ∀ i, (placeField i)ˣ)
    (hP : ∀ i, Langlands.NormalizedIntertwining.Archimedean.IsNormalizedPresentation
      (standardPlaceSystem i) (a i) (B := blockShape r t) LocalJacquet.swapBlocks
      (standardPairBlocks bR bR' bC bC' hbC hbC' i) (P i))
    (μS : ∀ v : S, Measure (Rect v.1)) [∀ v, (μS v).IsAddHaarMeasure]
    (μ : ∀ i : Index F, AdditiveHaarMeasure (placeField i))
    (cf : S → ℂ) (κ : Index F → ℝ≥0) (g : AdelicGL F N) {d : ℕ}
    (Λ : Fin d → (⨂[ℂ] v : S, PairSpace D Dd v.1) →ₗ[ℂ] PairFinite T (dualRealization T'))
    (f_fin : Fin d → ∀ v : S, (padicData v.1).ShahidiSourceSpace hm hn 0 (π₁ v.1) (π₂ v.1))
    (f_inf : Fin d → ∀ i, inducedKFinite (standardPairBlocks bR bR' bC bC' hbC hbC' i)
      (placeParameter r t 0))
    (z₀ : ℂ) (hz₀ : 0 ≤ z₀.re) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G z₀ ∧
      (fun s => blockSwapGlobalNormalizedValue e₀ e₁ D Dd S μS μ Q P cf κ s g Λ f_fin f_inf)
        =ᶠ[𝓝[≠] z₀] G := by
  have hirr : ∀ i k, (standardPairBlocks bR bR' bC bC' hbC hbC' i k).IsIrreducibleAdmissible := by
    rintro (v | v)
    · exact realStandardPairBlocks_isIrreducibleAdmissible T (dualRealization T') v (hR v).1
        (hR v).2
    · exact complexStandardPairBlocks_isIrreducibleAdmissible T (dualRealization T') v (hC v).1
        (hC v).2
  exact exists_analyticAt_eventuallyEq_blockSwapGlobalNormalizedValue e₀ e₁ D Dd S hI₀ hA₀ hI₁
    hA₁ ψv ν L ε Q₀ Q hQ P (fun i j => (hirr i _).2) a hP
    (fun i ds ds' hds hds' => standardPairBlocks_normalizingFactors_eq T (dualRealization T') hR
      hC i (a i) ds ds' hds hds')
    μS μ cf κ g Λ f_fin f_inf z₀
    (isBlockSwapLocalNormalizedHolomorphicAt_of_nonneg hloc hT hT' D Dd S hI₀ hA₀ hI₁ hA₁ ψv ν
      hR hC a hz₀)

/-- A function `f : ℂ → ℂ` has only removable singularities on the closed right half-plane: at
every `z₀` with `0 ≤ Re z₀` it agrees, on a punctured neighbourhood of `z₀`, with a function
analytic at `z₀`. -/
def HasRemovableSingularitiesOnClosedRightHalfPlane (f : ℂ → ℂ) : Prop :=
  ∀ z₀ : ℂ, 0 ≤ z₀.re → ∃ G : ℂ → ℂ, AnalyticAt ℂ G z₀ ∧ f =ᶠ[𝓝[≠] z₀] G

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- **Holomorphy of the completed normalization on the closed right half-plane.** Under the
hypotheses of `blockSwapCompletedNormalizedValue_meromorphicEq_standard`, together with the local
holomorphy inputs `BlockSwapLocalHolomorphyInputs` and unitary central characters of `T` and
`dualRealization T'`, the data of that theorem can be chosen so that, in addition to its
conclusion, the completed normalization `standardBlockSwapCompletedNormalizedValue e S dR dC aR aC
M Λ` of the block-swap integral `M` has only removable singularities on `0 ≤ Re z`. -/
theorem blockSwapCompletedNormalizedValue_removableSingularities_standard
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
                  κ z (GeneralLinearGroupPoints.adelicHomeomorph F N g) Λf f_fin f_inf) ∧
              HasRemovableSingularitiesOnClosedRightHalfPlane
                (standardBlockSwapCompletedNormalizedValue e S dR dC aR aC M Λ) := by
  obtain ⟨bR, bR', bC, bC', hbC, hbC', esR, esC, e₀, e₁, dR, dC, hparR, hparC, he₀, he₁, hrest⟩ :=
    blockSwapCompletedNormalizedValue_meromorphicEq_standard D Dd e S hD hP₂ hDd hI hA hφ hsph hspan
      hπ₁ hπ₁simple hπ₂ hπ₂simple μS hμS μ aR aC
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

end Langlands.Global.CuspidalPairEisenstein
