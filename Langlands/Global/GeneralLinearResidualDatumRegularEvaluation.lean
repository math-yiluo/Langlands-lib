import Langlands.Global.GeneralLinearResidualDatumSourceContinuation
import Langlands.Global.GeneralLinearResidualDatumNormalizedProduct

/-! # Products of regular normalized operators at zero with the original coefficients -/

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
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

local notation "N" => (r + r + 2)
local notation "Rect" v:max => Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion F v)
local notation "hm" => Nat.succ_pos r
local notation "hn" => Nat.succ_pos r
set_option quotPrecheck false in
local notation "padicData" v:max => (CompletionPadic.padicField v).canonicalTopologicalData
private local instance (v : FinitePlace F) : MeasurableSpace (FiniteCompletion F v) := borel _
private local instance (v : FinitePlace F) : BorelSpace (FiniteCompletion F v) := ⟨rfl⟩
variable [CompactSpace (AdeleQuotient F)]
  {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F r}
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
  Classification.twoBlockFactors (Nat.succ_pos r) (Nat.succ_pos r)
    (canonRep v (r + 1) (D.localFactor v).obj (padicSmooth v (D.localFactor v)))
    (canonRep v (r + 1) (Dd.localFactor v).obj (padicSmooth v (Dd.localFactor v)))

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
open _root_.Langlands.AlgebraicGeometry _root_.Langlands.CategoryTheory GroupScheme GeneralLinearGroupPoints
open Langlands.Automorphic.DiscreteHeckeIsolation
open CuspidalPairPoles (IsTrivialOnSplitCentre completedPairEpsilonProduct FinitePairLChoice
  archimedeanPairProduct)
open HeckeFunctionalEquation (standardGlobalAdditiveCharacter)
attribute [local instance] discreteHeckeGeneralLinearIsAffine discreteHeckeGeneralLinearLocallyOfFiniteType
open CuspidalPairPoles (cuspidalPairPole)
open HeckeFunctionalEquation (standardGlobalAdditiveCharacter_diagonal)
open CuspidalPairFunctionalEquation (nonempty_finitePairFactorChoice exists_isUnramifiedOutside)
open private factor_conditions infiniteMeasures from Langlands.Global.GeneralLinearResidualPairEstimates

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)

/-- A value obtained by applying regular normalized local operators to the
same data that expand the section. All measure scales are positive and the
finite character factors are those of the first block. -/
def IsRegularSwapEvaluation (S : Finset (FinitePlace F)) (φ : AdelicGL F N → ℂ)
    (g : AdelicGL F N) (x : ℂ) : Prop :=
  ∃ (π : ∀ i : Index F, Blocks (placeField i) (blockShape r r))
    (e₀ : ∀ i, (π i (0 : Fin 2)).KFinite ≃ₗ[ℂ] T.placeDensityModels.subspace i)
    (e₁ : ∀ i, (π i (1 : Fin 2)).KFinite ≃ₗ[ℂ] (dualRealization T').placeDensityModels.subspace i)
    (μS : ∀ v : S, Measure (Rect v.1)) (hμ : ∀ v, (μS v).IsAddHaarMeasure)
    (μ : ∀ i : Index F, AdditiveHaarMeasure (placeField i))
    (ψv : ∀ v : S, letI := (padicData v.1).topology
      UnitaryAdditiveCharacter (padicField v.1).Carrier)
    (ν : ∀ v : S, LocalFactor.PadicAbelian.SelfDualHaar (padicData v.1) (ψv v))
    (Q : ∀ v : S, FinFamily v.1)
    (P : ∀ i, MeromorphicFamily
      (B' := NormalizedIntertwining.permutedShape (blockShape r r) LocalJacquet.swapBlocks) (π i)
      (permutedBlocks (B := blockShape r r) LocalJacquet.swapBlocks (π i)) id
      (NormalizedIntertwining.permutedParameter (B := blockShape r r) LocalJacquet.swapBlocks))
    (cf : S → ℂ) (κ : Index F → ℝ≥0) (d : ℕ)
    (Λf : Fin d → (⨂[ℂ] v : S, PairSpace D Dd v.1) →ₗ[ℂ] PairFinite T (dualRealization T'))
    (f_fin : Fin d → ∀ v : S, (padicData v.1).ShahidiSourceSpace hm hn 0 (π₁ v.1) (π₂ v.1))
    (f_inf : Fin d → ∀ i, inducedKFinite (π i) (placeParameter r r 0)),
    (∀ i k, (π i k).IsIrreducibleAdmissible) ∧
    (∀ i, IsBlockModel T.placeDensityModels i (π i (0 : Fin 2)) (e₀ i)) ∧
    (∀ i, IsBlockModel (dualRealization T').placeDensityModels i (π i (1 : Fin 2)) (e₁ i)) ∧
    (∀ v, IsSwapCharacterFactor D r v.1 (cf v)) ∧ (∀ i, 0 < κ i) ∧
    IsRegularSwapSystem D Dd S ψv ν π (standardPlaceUnits 1 1) Q P 0 ∧
    IsSwapSourceExpansion e₀ e₁ D Dd S φ g Λf f_fin f_inf ∧
    (letI := hμ
     x = blockSwapGlobalNormalizedValue e₀ e₁ D Dd S μS μ Q P cf κ 0 g Λf f_fin f_inf)

set_option maxHeartbeats 16000000 in
/-- At any integral-outside point the normalized limit is a positive common
multiple of a regular local product computed on an expansion of the input. -/
theorem exists_regularSwapEvaluation_of_unramified
    (hsT : IsTrivialOnSplitCentre T) (hsT' : IsTrivialOnSplitCentre T')
    {P₂ : CuspidalSpectralPresentation.{0,0} T'}
    {h : HasIrreducibleAdmissibleComponents D} {h₂ : HasIrreducibleAdmissibleComponents P₂}
    (hd : HasIrreducibleAdmissibleComponents Dd)
    (e : FinitePairFactorChoice (standardGlobalAdditiveCharacter F) D P₂ P₂ D h h₂ h₂ h)
    (S : Finset (FinitePlace F)) (he : e.IsUnramifiedOutside S)
    (hD : D.exceptional ⊆ S) (hP₂ : P₂.exceptional ⊆ S) (hDd : Dd.exceptional ⊆ S)
    {φ : AdelicGL F N → ℂ} (hφ : IsSection T T' φ) (hsph : IsSphericalSectionOutside T T' S φ) :
    ∃ c : ℝ, 0 < c ∧ ∀ g : AdelicGroupPoints F GLG, IsIntegralOutside S (adelicHomeomorph F N g) →
      ∃ x : ℂ, IsRegularSwapEvaluation D Dd S φ (adelicHomeomorph F N g) x ∧
        IsNormalizedSwapLimit T T' φ g (c * x) := by
  obtain ⟨hπ₁, hπ₁simple⟩ := factor_conditions D h
  obtain ⟨hπ₂, hπ₂simple⟩ := factor_conditions Dd hd
  choose μS hhaar hμS using fun v : S => exists_completion_haar_heq v.1 (r+1) (r+1) (e.measure v.1)
  obtain ⟨bR, bR', bC, bC', hbC, hbC', esR, esC, e₀, e₁, dR, dC, P₀, P', hparR, hparC, he₀, he₁,
    hirr, hadm, hP, hprod⟩ := exists_standardBlockSwapArchimedeanData T T' 1 1
  obtain ⟨_, hΛexists⟩ := cuspidalPairPole.{0, 0} F r r T T' hsT hsT' D P₂ h h₂
  obtain ⟨Λ, hc, hprof, _⟩ := hΛexists (FinitePairLChoice.ofFactorChoice e) bR esR
    (fun v => (hparR v).1) (fun v => (hparR v).2.2) bC esC (fun v => (hparC v).1)
    (fun v => (hparC v).2.2)
  obtain ⟨⟨L, hL⟩, -⟩ := cuspidalPairBoundaryNonvanishing.{0, 0} F r r T T'
    (cuspidalSplitCentreUnitaryCentralCharacter F r T hsT)
    (cuspidalSplitCentreUnitaryCentralCharacter F r T' hsT') D P₂ S hD hP₂
  have hbase : HasJointBaseSections e₀ e₁ D Dd S φ := fun g =>
    jointLocalSections_full D Dd S e₀ e₁ hφ he₀ he₁ 0
      (fun _ hv => comp_blockSwapFiniteBase g hv) (infinite_blockSwapFiniteBase S g) h hd
  have hJ := jointBlockSwapFlatFactorization_of_base e₀ e₁ D Dd S hbase he₀ he₁ hirr
    (fun v _ => hπ₁ v) (fun v _ => hπ₁simple v) (fun v _ => hπ₂ v)
    (fun v _ => hπ₂simple v) μS infiniteMeasures
  have hc' : (FinitePairLChoice.ofFactorChoice e).IsCompletedLFunction
      (archimedeanPairProduct (fun v => dR v 0) (fun v => (dR v 1).map realParameterSystem.dual)
        (fun v => dC v 0) (fun v => (dC v 1).map complexParameterSystem.dual)) Λ := by
    rw [hprod]
    exact hc
  obtain ⟨Q₀, Q, cf, P, κ, a₁, hQc, hPc, hreg, κ₀, hκ₀, σ, hM⟩ :=
    exists_swapSourceContinuation e₀ e₁ D Dd e S hD hP₂ hDd
      (fun v => (hd v.1).1) (fun v => (hd v.1).2) hφ hsph μS hμS infiniteMeasures hJ
      dR dC 1 1 hP hadm hprof.meromorphic hc' hL
  obtain ⟨hQw, hPw⟩ := hreg ((a₁ + 1 : ℝ) : ℂ) (by simp)
  obtain ⟨Qz, Pz, hz, hlim⟩ := exists_regular_blockSwapGlobalNormalizedValue D Dd hsT hsT' h hd S
    (fun v => e.additive v.1) (fun v => ⟨e.measure v.1, e.measure_spec v.1⟩)
    (hbC := hbC) (hbC' := hbC') (fun v => ⟨(hparR v).1, (hparR v).2.1⟩)
    (fun v => ⟨(hparC v).1, (hparC v).2.1⟩) e₀ e₁ (standardPlaceUnits 1 1)
    Q (fun v => (hQc v).1.isNormalizedPresentation) P
    (fun i => (hPc i).1.isNormalizedPresentation) hQw hPw (z := 0) (by simp)
  refine ⟨κ₀, NNReal.coe_pos.mpr (pos_of_ne_zero hκ₀), fun g hg => ?_⟩
  obtain ⟨d, f_fin, Λf, f_inf, M, hsrc, hline, heq⟩ := hM g hg
  have ht := hlim μS infiniteMeasures cf κ (adelicHomeomorph F N g) Λf f_fin f_inf
  refine ⟨_, ⟨_, e₀, e₁, μS, hhaar, infiniteMeasures, _, _, Qz, Pz, cf, κ, d, Λf, f_fin, f_inf,
    hirr, he₀, he₁, fun v => (hQc v).2, fun i => (hPc i).2.1, hz, hsrc, rfl⟩, ?_⟩
  exact isNormalizedSwapLimit_of_standardProduct (hbC := hbC) (hbC' := hbC') (dR := dR) (dC := dC)
    he hparR hparC (fun i => (hPc i).1.1) hprof.meromorphic hc hline heq ht

/-- The finite set can be enlarged to accommodate the section, ramification,
the evaluation point and any prescribed finite set. -/
theorem exists_regularSwapEvaluation
    (hsT : IsTrivialOnSplitCentre T) (hsT' : IsTrivialOnSplitCentre T')
    (h : HasIrreducibleAdmissibleComponents D) (hd : HasIrreducibleAdmissibleComponents Dd)
    {φ : AdelicGL F N → ℂ} (hφ : IsSection T T' φ) (g : AdelicGroupPoints F GLG)
    (S₀ : Finset (FinitePlace F)) :
    ∃ (S : Finset (FinitePlace F)) (c : ℝ) (x : ℂ), S₀ ⊆ S ∧ D.exceptional ⊆ S ∧
      Dd.exceptional ⊆ S ∧ IsSphericalSectionOutside T T' S φ ∧
      IsIntegralOutside S (adelicHomeomorph F N g) ∧ 0 < c ∧
      IsRegularSwapEvaluation D Dd S φ (adelicHomeomorph F N g) x ∧
      IsNormalizedSwapLimit T T' φ g (c * x) := by
  obtain ⟨P₂,h₂⟩ := exists_presentation_hasIrreducibleAdmissibleComponents.{0} T'
  obtain ⟨e⟩ := nonempty_finitePairFactorChoice (standardGlobalAdditiveCharacter F)
    (standardGlobalAdditiveCharacter_diagonal F) D P₂ P₂ D h h₂ h₂ h
  obtain ⟨U,hD,hP₂,_,_,_,hu⟩ := exists_isUnramifiedOutside (standardGlobalAdditiveCharacter F)
    (standardGlobalAdditiveCharacter_diagonal F) D P₂ P₂ D h h₂ h₂ h
  obtain ⟨V,hV⟩ := hφ.exists_isSphericalSectionOutside
  obtain ⟨S,hS,hg⟩ := exists_isIntegralOutside (S₀ ∪ U ∪ V ∪ Dd.exceptional)
    (fun _ : Unit => adelicHomeomorph F N g)
  have hUS : U ⊆ S := fun v hv => hS (by simp [hv])
  have hdS : Dd.exceptional ⊆ S := Finset.subset_union_right.trans hS
  have hsph := hV.mono (show V ⊆ S from fun v hv => hS (by simp [hv]))
  obtain ⟨c,hc,hval⟩ := exists_regularSwapEvaluation_of_unramified D Dd hsT hsT' hd e S
    (fun v hv => hu e v fun hv' => hv (hUS hv')) (hD.trans hUS) (hP₂.trans hUS) hdS hφ hsph
  obtain ⟨x,hx,hlim⟩ := hval g (hg ())
  exact ⟨S,c,x,fun v hv => hS (by simp [hv]),hD.trans hUS,hdS,hsph,hg (),hc,hx,hlim⟩

open AdelicBlockParabolic

/-- For the repeated block it suffices to compare regular products with
nonzero inputs on the Levi. The finite presentation on the second block
can be the transport of the first along double duality. -/
theorem pointExclusion_of_regularSwapEvaluation
    (hT : IsTrivialOnSplitCentre T) (h : HasIrreducibleAdmissibleComponents D)
    {φ : AdelicGL F N → ℂ} (hφ : IsSection T (dualRealization T) φ)
    (htest : ∀ (D' : CuspidalSpectralPresentation.{0,0} (dualRealization (dualRealization T))),
      HEq D D' → HasIrreducibleAdmissibleComponents D' →
      ∀ (S : Finset (FinitePlace F)), D.exceptional ⊆ S → D'.exceptional ⊆ S →
        IsSphericalSectionOutside T (dualRealization T) S φ →
      ∀ (z : FullLevi F (blockShape r r)) (g : AdelicGL F N) (x : ℂ),
        g = (blockShape r r).leviEmbedding (Adeles F) z → IsIntegralOutside S g →
        φ g ≠ 0 → IsRegularSwapEvaluation D D' S φ g x → ∃ b : ℝ, 0 ≤ b ∧ x = b * φ g) :
    HasBlockSwapPointExclusion F r φ := by
  have aux : ∀ U : CuspidalOperatorRealization F r, T = U →
      ∃ D' : CuspidalSpectralPresentation.{0,0} U, HEq D D' ∧ HasIrreducibleAdmissibleComponents D' := by
    rintro _ rfl
    exact ⟨D, HEq.rfl, h⟩
  obtain ⟨D',hD',hd⟩ := aux _ (dualRealization_dualRealization F r T).symm
  apply pointExclusion_of_nonneg_normalizedSwapLimit hT
  intro z g he hne
  obtain ⟨S,c,x,_,hS,hS',hsph,hg,hc,hx,hlim⟩ := exists_regularSwapEvaluation D D' hT
    (isTrivialOnSplitCentre_dualRealization F r hT) h hd hφ g ∅
  obtain ⟨b,hb,hbx⟩ := htest D' hD' hd S hS hS' hsph z _ x he hg hne hx
  refine ⟨c * b, mul_nonneg hc.le hb, ?_⟩
  rw [Complex.ofReal_mul, mul_assoc]
  rw [hbx] at hlim
  exact hlim

end Langlands.Global.GeneralLinearResidual
