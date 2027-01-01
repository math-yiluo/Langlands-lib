import Langlands.Global.GeneralLinearResidualDatumSelfPairSign
import Langlands.Global.GeneralLinearResidualBlockSwapFullPointProfile

/-! # Evaluating the normalized block swap with regular local presentations -/

noncomputable section
open Filter Set Topology
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000
open scoped TensorProduct Classical ENNReal NNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.GeneralLinearResidual
open CuspidalPairEisenstein

open MeasureTheory NumberField Langlands.Automorphic InfinitePlaceFamily Langlands.Archimedean
open Langlands.NormalizedIntertwining.Archimedean GeneralLinearResidual Shahidi Semilocal Oneplace
open ArchimedeanPlaceModel ArchimedeanBridge ArchimedeanSection FiniteAdelicGL HarmonicAnalysis
  SmoothWeakIntegral OpenCellExhaustion FiniteTranslation

open private padicSmooth from Langlands.Global.Factors.CuspidalPairEisensteinPadicSemilocalIntertwining
variable {F : Type} [Field F] [NumberField F] {r t : ℕ}

local notation "N" => (r + t + 2)
local notation "Rect" v:max => Matrix (Fin (t + 1)) (Fin (r + 1)) (FiniteCompletion F v)
local notation "hm" => Nat.succ_pos r
local notation "hn" => Nat.succ_pos t
set_option quotPrecheck false in
local notation "padicData" v:max => (CompletionPadic.padicField v).canonicalTopologicalData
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

/-- Suppose the original local presentations are simultaneously regular somewhere
on the line. At any point where a second system of normalized presentations is
regular, its value computes the punctured limit for the first system. -/
theorem tendsto_blockSwapGlobalNormalizedValue_of_regular (S : Finset (FinitePlace F))
    (hI₀ : ∀ v : S, (D.localComponent v.1).IsIrreducible)
    (hA₀ : ∀ v : S, (D.localComponent v.1).IsAdmissible)
    (hI₁ : ∀ v : S, (Dd.localComponent v.1).IsIrreducible)
    (hA₁ : ∀ v : S, (Dd.localComponent v.1).IsAdmissible)
    (ψv : ∀ v : S, letI := (padicData v.1).topology
      UnitaryAdditiveCharacter (padicField v.1).Carrier)
    (ν : ∀ v : S, LocalFactor.PadicAbelian.SelfDualHaar (padicData v.1) (ψv v))
    (Q Q' : ∀ v : S, FinFamily v.1)
    (hQ : ∀ v : S, letI := (padicData v.1).topology
      Langlands.NormalizedIntertwining.IsNormalizedPresentation.{0, 0} (padicField v.1)
        (ψv v) (ν v) (Equiv.swap (0 : Fin 2) 1) (twoBlocks v.1) (Q v))
    (hQ' : ∀ v : S, letI := (padicData v.1).topology
      Langlands.NormalizedIntertwining.IsNormalizedPresentation.{0, 0} (padicField v.1)
        (ψv v) (ν v) (Equiv.swap (0 : Fin 2) 1) (twoBlocks v.1) (Q' v))
    (P P' : ∀ i, MeromorphicFamily
      (B' := NormalizedIntertwining.permutedShape (blockShape r t) LocalJacquet.swapBlocks) (π i)
      (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i)) id
      (NormalizedIntertwining.permutedParameter (B := blockShape r t) LocalJacquet.swapBlocks))
    (hadm : ∀ i j, IsAdmissibleGKModule
      ((permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i)) j).gkRep)
    (hcross : ∀ i x, (P' i).den x • (P i).num x = (P i).den x • (P' i).num x)
    (μS : ∀ v : S, Measure (Rect v.1)) [∀ v, (μS v).IsAddHaarMeasure]
    (μ : ∀ i : Index F, AdditiveHaarMeasure (placeField i))
    (cf : S → ℂ) (κ : Index F → ℝ≥0) (g : AdelicGL F N) {d : ℕ}
    (Λ : Fin d → (⨂[ℂ] v : S, PairSpace D Dd v.1) →ₗ[ℂ] PairFinite T (dualRealization T'))
    (f_fin : Fin d → ∀ v : S, (padicData v.1).ShahidiSourceSpace hm hn 0 (π₁ v.1) (π₂ v.1))
    (f_inf : Fin d → ∀ i, inducedKFinite (π i) (placeParameter r t 0))
    {w z : ℂ}
    (hQw : ∀ v : S, (Q v).IsRegularAt
      (Langlands.NormalizedIntertwining.balancedTwoBlockParameter w))
    (hPw : ∀ i, (P i).IsRegularAt (placeParameter r t w))
    (hQz : ∀ v : S, (Q' v).IsRegularAt
      (Langlands.NormalizedIntertwining.balancedTwoBlockParameter z))
    (hPz : ∀ i, (P' i).IsRegularAt (placeParameter r t z)) :
    Tendsto (fun s => blockSwapGlobalNormalizedValue e₀ e₁ D Dd S μS μ Q P cf κ s g Λ f_fin f_inf)
      (𝓝[≠] z) (𝓝 (blockSwapGlobalNormalizedValue e₀ e₁ D Dd S μS μ Q' P' cf κ z g Λ f_fin f_inf)) := by
  have hQ'w : ∀ v : S, ∃ (L' : Fin 2 → Fin 2 → Polynomial ℂ) (ε' : Fin 2 → Fin 2 → ℂˣ × ℤ)
      (Q₀' : FinFamily v.1), letI := (padicData v.1).topology
      Langlands.NormalizedIntertwining.IsNormalizedPresentationWith.{0, 0} (padicField v.1)
        (ψv v) (ν v) (Equiv.swap (0 : Fin 2) 1) (twoBlocks v.1) L' ε' Q₀' (Q' v) := hQ'
  choose L' ε' Q₀' hQ'w using hQ'w
  have hcont := (meromorphic_blockSwapGlobalNormalizedValue e₀ e₁ D Dd S hI₀ hA₀ hI₁ hA₁ ψv ν
    L' ε' Q₀' Q' hQ'w P' hadm μS μ cf κ g Λ f_fin f_inf).2 z hQz hPz
  have hd := differentiable_blockSwapGlobalNormalizingDenominator D Dd S Q P
  have hd' := differentiable_blockSwapGlobalNormalizingDenominator D Dd S Q' P'
  have hnear := hd'.continuous.continuousAt.eventually_ne
    (blockSwapGlobalNormalizingDenominator_ne_zero D Dd S Q' P' hQz hPz)
  rcases (hd.analyticAt z).eventually_eq_zero_or_eventually_ne_zero with h0 | hne
  · have ha : AnalyticOnNhd ℂ (blockSwapGlobalNormalizingDenominator D Dd S Q P) univ :=
      fun y _ => hd.analyticAt y
    have he := ha.eq_of_eventuallyEq (g := fun _ => 0) (fun _ _ => analyticAt_const) h0
    exact False.elim (blockSwapGlobalNormalizingDenominator_ne_zero D Dd S Q P hQw hPw
      (congrFun he w))
  · apply (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [hne, nhdsWithin_le_nhds hnear] with s hs hs'
    exact (blockSwapGlobalNormalizedValue_eq_of_cross e₀ e₁ D Dd S ψv ν Q Q' hQ hQ' P P'
      hcross μS μ cf κ s g Λ f_fin f_inf hs hs').symm

open _root_.Langlands.AlgebraicGeometry _root_.Langlands.CategoryTheory GroupScheme GeneralLinearGroupPoints
open Langlands.Automorphic.DiscreteHeckeIsolation
open CuspidalPairPoles (IsTrivialOnSplitCentre completedPairEpsilonProduct FinitePairLChoice
  archimedeanPairProduct)
open HeckeFunctionalEquation (standardGlobalAdditiveCharacter)
open private unitary_dual_of_split from Langlands.Global.GeneralLinearResidualBlockSwapLocalShift
attribute [local instance] discreteHeckeGeneralLinearIsAffine discreteHeckeGeneralLinearLocallyOfFiniteType
local notation "RP" => {v : InfinitePlace F // InfinitePlace.IsReal v}
local notation "CP" => {v : InfinitePlace F // InfinitePlace.IsComplex v}

/-- A specified system of local normalized presentations, all regular at the
parameters on the block-swap line over `z`. -/
def IsRegularSwapSystem (S : Finset (FinitePlace F))
    (ψv : ∀ v : S, letI := (padicData v.1).topology
      UnitaryAdditiveCharacter (padicField v.1).Carrier)
    (ν : ∀ v : S, LocalFactor.PadicAbelian.SelfDualHaar (padicData v.1) (ψv v))
    (π : ∀ i : Index F, Blocks (placeField i) (blockShape r t))
    (a : ∀ i : Index F, (placeField i)ˣ)
    (Q : ∀ v : S, FinFamily v.1)
    (P : ∀ i, MeromorphicFamily
      (B' := NormalizedIntertwining.permutedShape (blockShape r t) LocalJacquet.swapBlocks) (π i)
      (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i)) id
      (NormalizedIntertwining.permutedParameter (B := blockShape r t) LocalJacquet.swapBlocks))
    (z : ℂ) : Prop :=
  (∀ v : S, (letI := (padicData v.1).topology;
    Langlands.NormalizedIntertwining.IsNormalizedPresentation.{0, 0} (padicField v.1)
      (ψv v) (ν v) (Equiv.swap (0 : Fin 2) 1) (twoBlocks v.1) (Q v)) ∧
    (Q v).IsRegularAt (Langlands.NormalizedIntertwining.balancedTwoBlockParameter z)) ∧
  ∀ i, IsNormalizedPresentation (standardPlaceSystem i) (a i) (B := blockShape r t)
    LocalJacquet.swapBlocks (π i) (P i) ∧ (P i).IsRegularAt (placeParameter r t z)

/-- The regular local product computes the punctured limit of the original product
throughout the closed right half-plane. The two systems of presentations may
use different denominators. -/
theorem exists_regular_blockSwapGlobalNormalizedValue
    (hT : IsTrivialOnSplitCentre T) (hT' : IsTrivialOnSplitCentre T')
    (h : HasIrreducibleAdmissibleComponents D) (hd : HasIrreducibleAdmissibleComponents Dd)
    (S : Finset (FinitePlace F))
    (ψv : ∀ v : S, letI := (padicData v.1).topology
      UnitaryAdditiveCharacter (padicField v.1).Carrier)
    (ν : ∀ v : S, LocalFactor.PadicAbelian.SelfDualHaar (padicData v.1) (ψv v))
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
    (a : ∀ i : Index F, (placeField i)ˣ)
    (Q : ∀ v : S, FinFamily v.1)
    (hQ : ∀ v : S, letI := (padicData v.1).topology
      Langlands.NormalizedIntertwining.IsNormalizedPresentation.{0, 0} (padicField v.1)
        (ψv v) (ν v) (Equiv.swap (0 : Fin 2) 1) (twoBlocks v.1) (Q v))
    (P : ∀ i, MeromorphicFamily
      (B' := NormalizedIntertwining.permutedShape (blockShape r t) LocalJacquet.swapBlocks)
      (standardPairBlocks bR bR' bC bC' hbC hbC' i)
      (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks
        (standardPairBlocks bR bR' bC bC' hbC hbC' i)) id
      (NormalizedIntertwining.permutedParameter (B := blockShape r t) LocalJacquet.swapBlocks))
    (hP : ∀ i, IsNormalizedPresentation (standardPlaceSystem i) (a i) (B := blockShape r t)
      LocalJacquet.swapBlocks (standardPairBlocks bR bR' bC bC' hbC hbC' i) (P i))
    {w : ℂ} (hQw : ∀ v : S, (Q v).IsRegularAt
      (Langlands.NormalizedIntertwining.balancedTwoBlockParameter w))
    (hPw : ∀ i, (P i).IsRegularAt (placeParameter r t w))
    {z : ℂ} (hz : 0 ≤ z.re) :
    ∃ (Q' : ∀ v : S, FinFamily v.1) (P' : ∀ i, MeromorphicFamily
      (B' := NormalizedIntertwining.permutedShape (blockShape r t) LocalJacquet.swapBlocks)
      (standardPairBlocks bR bR' bC bC' hbC hbC' i)
      (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks
        (standardPairBlocks bR bR' bC bC' hbC hbC' i)) id
      (NormalizedIntertwining.permutedParameter (B := blockShape r t) LocalJacquet.swapBlocks)),
      IsRegularSwapSystem D Dd S ψv ν (standardPairBlocks bR bR' bC bC' hbC hbC') a Q' P' z ∧
      ∀ (μS : ∀ v : S, Measure (Rect v.1)) [∀ v, (μS v).IsAddHaarMeasure]
        (μ : ∀ i : Index F, AdditiveHaarMeasure (placeField i))
        (cf : S → ℂ) (κ : Index F → ℝ≥0) (g : AdelicGL F N) {d : ℕ}
        (Λ : Fin d → (⨂[ℂ] v : S, PairSpace D Dd v.1) →ₗ[ℂ] PairFinite T (dualRealization T'))
        (f_fin : Fin d → ∀ v : S, (padicData v.1).ShahidiSourceSpace hm hn 0 (π₁ v.1) (π₂ v.1))
        (f_inf : Fin d → ∀ i, inducedKFinite (standardPairBlocks bR bR' bC bC' hbC hbC' i)
          (placeParameter r t 0)),
        Tendsto (fun s => blockSwapGlobalNormalizedValue e₀ e₁ D Dd S μS μ Q P cf κ s g Λ f_fin f_inf)
          (𝓝[≠] z) (𝓝 (blockSwapGlobalNormalizedValue e₀ e₁ D Dd S μS μ Q' P' cf κ z g Λ f_fin f_inf)) := by
  have hirr : ∀ i k, (standardPairBlocks bR bR' bC bC' hbC hbC' i k).IsIrreducibleAdmissible := by
    rintro (v | v)
    · exact realStandardPairBlocks_isIrreducibleAdmissible T (dualRealization T') v (hR v).1 (hR v).2
    · exact complexStandardPairBlocks_isIrreducibleAdmissible T (dualRealization T') v (hC v).1 (hC v).2
  obtain ⟨hQz, hPz⟩ := isBlockSwapLocalNormalizedHolomorphicAt_of_nonneg
    (hbC := hbC) (hbC' := hbC') blockSwapLocalHolomorphyInputs
    (cuspidalSplitCentreUnitaryCentralCharacter F r T hT) (unitary_dual_of_split hT') D Dd S
    (fun v => (h v.1).1) (fun v => (h v.1).2) (fun v => (hd v.1).1) (fun v => (hd v.1).2)
    ψv ν hR hC a hz
  have hQz' : ∀ v : S, ∃ Q' : FinFamily v.1, (letI := (padicData v.1).topology;
      Langlands.NormalizedIntertwining.IsNormalizedPresentation.{0, 0} (padicField v.1)
        (ψv v) (ν v) (Equiv.swap (0 : Fin 2) 1) (twoBlocks v.1) Q') ∧
      Q'.IsRegularAt (Langlands.NormalizedIntertwining.balancedTwoBlockParameter z) := hQz
  choose Q' hQ' hQ'reg using hQz'
  unfold Langlands.NormalizedIntertwining.Archimedean.IsNormalizedHolomorphicAt at hPz
  choose P' hP' hP'reg using hPz
  have hcross : ∀ i x, (P' i).den x • (P i).num x = (P i).den x • (P' i).num x := fun i =>
    normalizedPresentation_cross_eq_of_factors_eq
      (standardPlaceSystem i) (differentiable_standardPlaceSystem_pairEpsilon i (a i))
      (fun ds ds' hds hds' => standardPairBlocks_normalizingFactors_eq T (dualRealization T') hR
        hC i (a i) ds ds' hds hds') (hP i) (hP' i)
  refine ⟨Q',P',⟨fun v => ⟨hQ' v,hQ'reg v⟩,fun i => ⟨hP' i,hP'reg i⟩⟩,?_⟩
  intro μS _ μ cf κ g d Λ f_fin f_inf
  exact tendsto_blockSwapGlobalNormalizedValue_of_regular e₀ e₁ D Dd S
    (fun v => (h v.1).1) (fun v => (h v.1).2) (fun v => (hd v.1).1) (fun v => (hd v.1).2)
    ψv ν Q Q' hQ hQ' P P' (fun i _ => (hirr i _).2) hcross μS μ cf κ g Λ f_fin f_inf
    hQw hPw hQ'reg hP'reg

/-- On equal ranks with swapped dual presentations, a meromorphic local product
for the standard normalization computes the normalized swap limit. -/
theorem isNormalizedSwapLimit_of_standardProduct {U : CuspidalOperatorRealization F r}
    {D : CuspidalSpectralPresentation.{0,0} T} {D' : CuspidalSpectralPresentation.{0,0} U}
    {h : HasIrreducibleAdmissibleComponents D} {h' : HasIrreducibleAdmissibleComponents D'}
    {e : FinitePairFactorChoice (standardGlobalAdditiveCharacter F) D D' D' D h h' h' h}
    {S : Finset (FinitePlace F)} (he : e.IsUnramifiedOutside S)
    {bR bR' esR : RP → List RealBlock} {bC bC' esC : CP → List ComplexCharacterData}
    {hbC : ∀ v, (bC v).length = r + 1} {hbC' : ∀ v, (bC' v).length = r + 1}
    {dR : RP → Fin 2 → List RealBlock} {dC : CP → Fin 2 → List ComplexCharacterData}
    (hparR : ∀ v, T.realization.HasRealPlaceParameter v (bR v) ∧
      (dualRealization U).realization.HasRealPlaceParameter v (bR' v) ∧
      U.realization.HasRealPlaceParameter v (esR v))
    (hparC : ∀ v, T.realization.HasComplexPlaceParameter v (bC v) ∧
      (dualRealization U).realization.HasComplexPlaceParameter v (bC' v) ∧
      U.realization.HasComplexPlaceParameter v (esC v))
    (hps : ∀ i, IsBlockParameters (standardPlaceSystem i)
      (standardPairBlocks bR bR' bC bC' hbC hbC' i) (standardPlaceParams dR dC i))
    {φ : AdelicGL F (r + r + 2) → ℂ} {σ : ℝ}
    {g : AdelicGroupPoints F (GeneralLinear.groupScheme (Fin (r + r + 2)) (CommRingCat.of F))}
    {Λ M G : ℂ → ℂ} (hΛm : Meromorphic Λ)
    (hΛ : (FinitePairLChoice.ofFactorChoice e).IsCompletedLFunction
      (archimedeanPairProduct bR esR bC esC) Λ)
    (hM : IsBlockSwapLineContinuationAt F r r φ σ g M) {c x : ℂ}
    (hEq : FunctionalEquationComparison.MeromorphicEq
      (standardBlockSwapCompletedNormalizedValue e S dR dC 1 1 M Λ) (fun z => c * G z))
    (ht : Tendsto G (𝓝[≠] 0) (𝓝 x)) : IsNormalizedSwapLimit T U φ g (c * x) := by
  have hE := completedPairEpsilonProduct_blockSwap_eq T U hparR hparC hps e S 1 1
  unfold standardBlockSwapCompletedNormalizedValue at hEq
  rw [hE] at hEq
  refine ⟨_, σ, M, ⟨D, D', h, h', e, S, bR, esR, bC, esC, Λ, he, fun v => (hparR v).1,
    fun v => (hparR v).2.2, fun v => (hparC v).1, fun v => (hparC v).2.2, hΛm, hΛ, rfl⟩,
    hM, ?_⟩
  exact (ht.const_mul c).congr' (hEq 0).symm

end Langlands.Global.GeneralLinearResidual
