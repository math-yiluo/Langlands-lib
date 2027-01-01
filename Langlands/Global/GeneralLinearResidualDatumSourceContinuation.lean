import Langlands.Global.GeneralLinearResidualDatumSourceExpansion
import Langlands.Global.GeneralLinearResidualBlockSwapGeneralPointProfile

/-! # Continuation with the original section coefficients -/

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000
open scoped TensorProduct Classical ENNReal NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.GeneralLinearResidual
open CuspidalPairEisenstein

open MeasureTheory NumberField Langlands.Automorphic InfinitePlaceFamily Langlands.Archimedean
open Langlands.NormalizedIntertwining.Archimedean GeneralLinearResidual Shahidi Semilocal Oneplace
open ArchimedeanPlaceModel ArchimedeanBridge ArchimedeanSection FiniteAdelicGL HarmonicAnalysis
  SmoothWeakIntegral OpenCellExhaustion FiniteTranslation
open private padicSmooth from
  Langlands.Global.Factors.CuspidalPairEisensteinPadicSemilocalIntertwining

variable {F : Type} [Field F] [NumberField F] {r t : ℕ}

local notation "N" => (r + t + 2)
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)
local notation "Rect" v:max => Matrix (Fin (t + 1)) (Fin (r + 1)) (FiniteCompletion F v)
local notation "MatInf" => Matrix (Fin (t + 1)) (Fin (r + 1)) (InfiniteAdeles F)
local notation "hm" => Nat.succ_pos r
local notation "hn" => Nat.succ_pos t
set_option quotPrecheck false in
local notation "padicData" v:max => (CompletionPadic.padicField v).canonicalTopologicalData

private local instance : MeasurableSpace (Matrix (Fin (t + 1)) (Fin (r + 1)) (Adeles F)) :=
  borel _
private local instance : BorelSpace (Matrix (Fin (t + 1)) (Fin (r + 1)) (Adeles F)) := ⟨rfl⟩
private local instance (v : FinitePlace F) : MeasurableSpace (FiniteCompletion F v) := borel _
private local instance (v : FinitePlace F) : BorelSpace (FiniteCompletion F v) := ⟨rfl⟩

variable [CompactSpace (AdeleQuotient F)]
  {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
  {π : ∀ i : Index F, Blocks (placeField i) (blockShape r t)}
  (e₀ : ∀ i, (π i (0 : Fin 2)).KFinite ≃ₗ[ℂ] T.placeDensityModels.subspace i)
  (e₁ : ∀ i, (π i (1 : Fin 2)).KFinite ≃ₗ[ℂ] (dualRealization T').placeDensityModels.subspace i)
  (D : CuspidalSpectralPresentation.{0, 0} T)
  (Dd : CuspidalSpectralPresentation.{0, 0} (dualRealization T'))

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
open FunctionalEquationComparison (MeromorphicEq NonzeroMeromorphic)
open CuspidalPairBoundaryNonvanishing (IsPartialPairLFunction)

variable {Td : CuspidalOperatorRealization F r} {Td₂ : CuspidalOperatorRealization F t}
  {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles F)}
  {P₂ : CuspidalSpectralPresentation.{0, 0} T'} {Pd : CuspidalSpectralPresentation.{0, 0} Td}
  {Pd₂ : CuspidalSpectralPresentation.{0, 0} Td₂}

/-- The same coefficients recover the section at parameter zero and express the
completed meromorphic continuation as a product of normalized operators. -/
def HasSwapSourceContinuation (S : Finset (FinitePlace F)) (φ : AdelicGL F N → ℂ)
    (μS : ∀ v : S, Measure (Rect v.1)) [∀ v, (μS v).IsAddHaarMeasure]
    (μ : ∀ i : Index F, AdditiveHaarMeasure (placeField i))
    (Q : ∀ v : S, FinFamily v.1)
    (P : ∀ i, MeromorphicFamily
        (B' := NormalizedIntertwining.permutedShape (blockShape r t) LocalJacquet.swapBlocks)
        (π i) (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i)) id
        (NormalizedIntertwining.permutedParameter (B := blockShape r t) LocalJacquet.swapBlocks))
    (cf : S → ℂ) (κ : Index F → ℝ≥0) (κ₀ : ℝ≥0) (Λ E : ℂ → ℂ)
    (σ : ℝ) (g : AdelicGroupPoints F GLG) : Prop :=
  ∃ (d : ℕ) (f_fin : Fin d → ∀ v : S,
      (padicData v.1).ShahidiSourceSpace hm hn 0 (π₁ v.1) (π₂ v.1))
    (Λf : Fin d → (⨂[ℂ] v : S, PairSpace D Dd v.1) →ₗ[ℂ] PairFinite T (dualRealization T'))
    (f_inf : Fin d → ∀ i, inducedKFinite (π i) (placeParameter r t 0)) (M : ℂ → ℂ),
    IsSwapSourceExpansion e₀ e₁ D Dd S φ (GeneralLinearGroupPoints.adelicHomeomorph F N g)
      Λf f_fin f_inf ∧
    IsBlockSwapLineContinuationAt F r t φ σ g M ∧
    MeromorphicEq (blockSwapCompletedNormalizedValue M Λ E)
      (fun z => ((κ₀ : ℝ) : ℂ) * blockSwapGlobalNormalizedValue e₀ e₁ D Dd S μS μ Q P cf κ z
        (GeneralLinearGroupPoints.adelicHomeomorph F N g) Λf f_fin f_inf)

set_option maxHeartbeats 16000000 in
/-- Pointwise factorization for points integral off the fixed finite set, with a
common right half-plane and common choices of local normalized presentations. -/
theorem exists_swapSourceContinuation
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
          Langlands.NormalizedIntertwining.IsNormalizedPresentationWith.{0, 0} (padicField v.1)
            (e.additive v.1) ⟨e.measure v.1, e.measure_spec v.1⟩ (Equiv.swap (0 : Fin 2) 1)
            (twoBlocks v.1) (fun _ _ => e.lPolynomial v.1) (fun _ _ => e.epsilon v.1)
            (Q₀ v) (Q v)) ∧ IsSwapCharacterFactor D t v.1 (cf v)) ∧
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
        HasSwapSourceContinuation e₀ e₁ D Dd S φ μS μ Q P cf κ κ₀ Λ
          (completedPairEpsilonProduct e S (fun v => dR v 0)
            (fun v => (dR v 1).map realParameterSystem.dual) (fun v => dC v 0)
            (fun v => (dC v 1).map complexParameterSystem.dual) aR aC) σ g := by
  obtain ⟨Q₀, Q, cf, P, κ, a₁, hQc, hPc, hreg, hfac⟩ :=
    exists_swapSourceExpansion e₀ e₁ D Dd e S hI hA hφ hsph.1 μS hμS μ hJ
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
  obtain ⟨d, f_fin, Λf, f_inf, hsource, hval⟩ :=
    hfac (GeneralLinearGroupPoints.adelicHomeomorph F N g) hgint
  obtain ⟨M, hMm, hMeq⟩ := hMline g
  have hNm := meromorphic_blockSwapGlobalNormalizedValue_of_factorChoice e₀ e₁ D Dd e S hI hA Q₀ Q
    (fun v => (hQc v).1) P hadm μS μ cf κ (GeneralLinearGroupPoints.adelicHomeomorph F N g) Λf
    f_fin f_inf
  have hMσ : ∀ z : ℂ, max σM (max σR (max σI a₁)) < z.re → M z = blockSwapStandardIntegral F r t
      (blockSwapSchemeSection F r t φ) (z • lineParameter F r t) g := fun z hz =>
    hMeq z (lt_of_le_of_lt (le_max_left _ _) hz)
  refine ⟨d, f_fin, Λf, f_inf, M, hsource, ⟨hMm, hMσ⟩, ?_⟩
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

end Langlands.Global.GeneralLinearResidual
