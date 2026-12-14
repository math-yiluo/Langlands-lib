import Langlands.Global.GeneralLinearResidualBlockSwapGlobalGrowth
import Langlands.Global.GeneralLinearResidualBlockSwapPairingPoleProfile

/-! # Quotient continuation at arbitrary adelic points -/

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

variable {F : Type u} [Field F] [NumberField F] {r t : ℕ}

local notation "N" => (r + t + 2)
local notation "Nv" => (r + 1 + (t + 1))
local notation "Rect" v:max => Matrix (Fin (t + 1)) (Fin (r + 1)) (FiniteCompletion F v)
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)
variable [CompactSpace (AdeleQuotient F)]
  {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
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


open CompletionPadic (padicField)
open LocalFactor.Archimedean
open Langlands.Global.CuspidalPairFunctionalEquation (FinitePairFactorChoice
  HasIrreducibleAdmissibleComponents)

variable {Td : CuspidalOperatorRealization F r} {Td₂ : CuspidalOperatorRealization F t}
  {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles F)}
  {P₂ : CuspidalSpectralPresentation.{u, u} T'} {Pd : CuspidalSpectralPresentation.{u, u} Td}
  {Pd₂ : CuspidalSpectralPresentation.{u, u} Td₂}


local notation "RP" => {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsReal v}
local notation "CP" =>
  {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsComplex v}

open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)

open CuspidalPairPoles (IsTrivialOnSplitCentre cuspidalPairPole)

open Langlands.ComplexAnalysis Filter
open CuspidalPairPoles (FinitePairLChoice)
private local instance (v : FinitePlace F) : MeasurableSpace (FiniteCompletion F v) := borel _

/-- Growth of compact evaluations for standard normalized presentations with
place parameters of the given pair. -/
def HasStandardBlockSwapArchimedeanGrowth (T : CuspidalOperatorRealization F r)
    (T' : CuspidalOperatorRealization F t) (aR : RP → ℝˣ) (aC : CP → ℂˣ) : Prop :=
  ∀ (bR bR' : RP → List RealBlock) (bC bC' : CP → List ComplexCharacterData)
    (hbC : ∀ v, (bC v).length = r + 1) (hbC' : ∀ v, (bC' v).length = t + 1),
    (∀ v, T.realization.HasRealPlaceParameter v (bR v) ∧
      (dualRealization T').realization.HasRealPlaceParameter v (bR' v)) →
    (∀ v, T.realization.HasComplexPlaceParameter v (bC v) ∧
      (dualRealization T').realization.HasComplexPlaceParameter v (bC' v)) →
    ∀ (dR : RP → Fin 2 → List RealBlock) (dC : CP → Fin 2 → List ComplexCharacterData)
      (P₀ P : ∀ i, MeromorphicFamily
            (B' := NormalizedIntertwining.permutedShape (blockShape r t) LocalJacquet.swapBlocks)
            (standardPairBlocks bR bR' bC bC' hbC hbC' i)
            (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks
              (standardPairBlocks bR bR' bC bC' hbC hbC' i)) id
            (NormalizedIntertwining.permutedParameter (B := blockShape r t)
              LocalJacquet.swapBlocks)),
      (∀ i, IsNormalizedPresentationWith (standardPlaceSystem i) (standardPlaceUnits aR aC i)
        (B := blockShape r t) LocalJacquet.swapBlocks
        (standardPairBlocks bR bR' bC bC' hbC hbC' i) (standardPlaceParams dR dC i)
        (P₀ i) (P i)) → HasBlockSwapArchimedeanQuotientGrowth P

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 4096 in
/-- The standard integral at each adelic point has a meromorphic continuation
with quotient growth, assuming growth for the normalized compact evaluations. -/
theorem blockSwapStandardIntegral_hasRightQuotientContinuation_of_local
    (D : CuspidalSpectralPresentation.{u, u} T)
    (Dd : CuspidalSpectralPresentation.{u, u} (dualRealization T'))
    (hsT : IsTrivialOnSplitCentre T) (hsT' : IsTrivialOnSplitCentre T')
    {h : HasIrreducibleAdmissibleComponents D}
    {h₂ : HasIrreducibleAdmissibleComponents P₂}
    {hd : HasIrreducibleAdmissibleComponents Pd}
    {hd₂ : HasIrreducibleAdmissibleComponents Pd₂}
    (e : FinitePairFactorChoice ψ D P₂ Pd Pd₂ h h₂ hd hd₂)
    (S : Finset (FinitePlace F)) (hD : D.exceptional ⊆ S) (hP₂ : P₂.exceptional ⊆ S)
    (hDd : Dd.exceptional ⊆ S)
    (hI : ∀ v, (Dd.localComponent v).IsIrreducible)
    (hA : ∀ v, (Dd.localComponent v).IsAdmissible)
    {φ : AdelicGL F N → ℂ} (hφ : IsSection T T' φ) (hsph : IsSphericalSectionOutside T T' S φ)
    (hspan : HasFiniteSliceSpan D.finiteSlice.subspace Dd.finiteSlice.subspace φ)
    (hπ₁ : ∀ v, (D.localFactor v).IsAdmissible)
    (hπ₁simple : ∀ v, IsSimpleModule (MonoidAlgebra ℂ (FiniteLocalGL F (r + 1) v))
      (SmoothRep.representation (D.localFactor v)).asModule)
    (hπ₂ : ∀ v, (Dd.localFactor v).IsAdmissible)
    (hπ₂simple : ∀ v, IsSimpleModule (MonoidAlgebra ℂ (FiniteLocalGL F (t + 1) v))
      (SmoothRep.representation (Dd.localFactor v)).asModule)
    (μFin : ∀ v : FinitePlace F, Measure (Rect v)) [∀ v, (μFin v).IsAddHaarMeasure]
    (hμFin : ∀ v, HEq (μFin v) (@RankinSelberg.rectangularMeasure _ _
      (padicField v).canonicalTopologicalData.topology
      (@borel _ (padicField v).canonicalTopologicalData.topology) (e.measure v) (t + 1) (r + 1)))
    (μ : ∀ i : Index F, AdditiveHaarMeasure (placeField i))
    (aR : {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsReal v} → ℝˣ)
    (aC : {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsComplex v} → ℂˣ)
    (hloc : HasStandardBlockSwapArchimedeanGrowth T T' aR aC)
    (g : AdelicGroupPoints F GLG) :
    HasRightQuotientContinuation (fun z => blockSwapStandardIntegral F r t
      (blockSwapSchemeSection F r t φ) (z • lineParameter F r t) g) := by
  obtain ⟨S', hSS', hg⟩ := exists_isIntegralOutside S
    (fun _ : Unit => GeneralLinearGroupPoints.adelicHomeomorph F N g)
  have hT : HasUnitaryCentralCharacter T := cuspidalSplitCentreUnitaryCentralCharacter F r T hsT
  obtain ⟨bR, bR', bC, bC', hbC, hbC', esR, esC, e₀, e₁, dR, dC, hparR, hparC, he₀, he₁, hrest⟩ :=
    blockSwapCompletedNormalizedValue_meromorphicEq_standard_of_isIntegralOutside D Dd
    e S' (hD.trans hSS') (hP₂.trans hSS') (hDd.trans hSS')
    (fun v => hI v.1) (fun v => hA v.1) hφ (hsph.mono hSS') hspan
    (fun v _ => hπ₁ v) (fun v _ => hπ₁simple v) (fun v _ => hπ₂ v) (fun v _ => hπ₂simple v)
    (fun v : S' => μFin v.1) (fun v => hμFin v.1) μ aR aC
  obtain ⟨-, hΛexists⟩ := cuspidalPairPole.{u, u} F r t T T' hsT hsT' D P₂ h h₂
  obtain ⟨Λ, hΛc, hprof, hb⟩ := hΛexists (FinitePairLChoice.ofFactorChoice e) bR esR
    (fun v => (hparR v).1) (fun v => (hparR v).2.2) bC esC (fun v => (hparC v).1)
    (fun v => (hparC v).2.2)
  obtain ⟨⟨L, hL⟩, -⟩ := cuspidalPairBoundaryNonvanishing.{u, u} F r t T T' hT
    (cuspidalSplitCentreUnitaryCentralCharacter F t T' hsT') D P₂ S' (hD.trans hSS') (hP₂.trans hSS')
  obtain ⟨P₀, Q₀, Q, cf, P, κ, a₁, -, hPc, -, κ₀, -, σ, hM⟩ := hrest hprof.meromorphic hΛc hL
  obtain ⟨d, f_fin, Λf, f_inf, M, hMm, hMint, hEq⟩ := hM g (hg ())
  refine ⟨σ, M, hMm, hMint, ?_⟩
  have hirr : ∀ i k, (standardPairBlocks bR bR' bC bC' hbC hbC' i k).IsIrreducibleAdmissible := by
    rintro (v | v)
    · exact realStandardPairBlocks_isIrreducibleAdmissible T (dualRealization T') v (hparR v).1
        (hparR v).2.1
    · exact complexStandardPairBlocks_isIrreducibleAdmissible T (dualRealization T') v (hparC v).1
        (hparC v).2.1
  have hP := hloc bR bR' bC bC' hbC hbC' (fun v => ⟨(hparR v).1, (hparR v).2.1⟩)
    (fun v => ⟨(hparC v).1, (hparC v).2.1⟩) dR dC P₀ P (fun i => (hPc i).1)
  have hN := hasRightQuotientGrowth_blockSwapGlobalNormalizedValue e₀ e₁ D Dd S'
    (fun v : S' => μFin v.1) μ Q P (fun i j => (hirr i _).2) hP cf κ
    (GeneralLinearGroupPoints.adelicHomeomorph F N g) Λf f_fin f_inf
  refine hasRightQuotientGrowth_of_completedPair_quotient e S' (fun v => dR v 0)
    (fun v => (dR v 1).map realParameterSystem.dual) (fun v => dC v 0)
    (fun v => (dC v 1).map complexParameterSystem.dual) aR aC hsT hsT'
    bR esR bC esC hΛc hprof hb ?_
  exact ((HasRightQuotientGrowth.const ((κ₀ : ℝ) : ℂ)).fun_mul hN).congr
    (eventuallyEq_codiscrete_iff_forall_eventuallyEq_nhdsNE.mpr hEq).symm

end Langlands.Global.CuspidalPairEisenstein
