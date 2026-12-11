import Langlands.Global.GeneralLinearResidualBlockSwapRightHalfPlanePoles

/-! # Residue of the block-swap integral at the pole of a contragredient pair -/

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

/-- The meromorphic order of the rank-one normalizing scalar `r = Λ(s) / (Λ(s + 1) E(s))` at `z₀`
is `ord_{z₀} Λ - ord_{z₀ + 1} Λ`, for meromorphic `Λ` and entire nowhere vanishing `E`. -/
theorem meromorphicOrderAt_rankOneNormalizingScalar {Λ E : ℂ → ℂ} (hΛm : Meromorphic Λ)
    (hE : ∀ s : ℂ, AnalyticAt ℂ E s ∧ E s ≠ 0) (z₀ : ℂ) :
    meromorphicOrderAt (rankOneNormalizingScalar Λ E) z₀ =
      meromorphicOrderAt Λ z₀ - meromorphicOrderAt Λ (z₀ + 1) := by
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
  exact (meromorphicOrderAt_congr hr).trans hqord

/-- `f` has residue `w` at `z₀` in the sense of a simple pole or better: `(z - z₀) f(z)` tends to
`w` as `z → z₀` with `z ≠ z₀`. For `f` meromorphic at `z₀` this says that the order of `f` at `z₀`
is at least `-1` and that the coefficient of `(z - z₀)⁻¹` in its Laurent expansion is `w`. -/
def HasResidueAt (f : ℂ → ℂ) (z₀ w : ℂ) : Prop :=
  Filter.Tendsto (fun z => (z - z₀) * f z) (𝓝[≠] z₀) (𝓝 w)

/-- **Residue at a simple pole of the normalizing scalar.** Let `Λ` be meromorphic with a simple
pole at `1` and a nonzero finite value at `2`, let `E` be entire and nowhere zero, and let
`M / r` agree near `1`, off `1`, with a function `G` analytic at `1`, where `r` is the rank-one
normalizing scalar of `Λ` and `E`. Then `(z - 1) M(z)` tends to `c G(1)` as `z → 1`, for a
constant `c ≠ 0`, the residue of `r` at `1`. -/
theorem exists_tendsto_sub_one_mul_of_eventuallyEq_analyticAt {Λ E M : ℂ → ℂ}
    (hΛm : Meromorphic Λ) (h1 : meromorphicOrderAt Λ 1 = ((-1 : ℤ) : WithTop ℤ))
    (h2 : meromorphicOrderAt Λ 2 = 0) (hE : ∀ s : ℂ, AnalyticAt ℂ E s ∧ E s ≠ 0)
    {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 1)
    (hEq : blockSwapCompletedNormalizedValue M Λ E =ᶠ[𝓝[≠] (1 : ℂ)] G) :
    ∃ c : ℂ, c ≠ 0 ∧ HasResidueAt M 1 (c * G 1) := by
  have hrord : meromorphicOrderAt (rankOneNormalizingScalar Λ E) 1 = ((-1 : ℤ) : WithTop ℤ) := by
    rw [meromorphicOrderAt_rankOneNormalizingScalar hΛm hE, h1,
      show (1 : ℂ) + 1 = 2 by norm_num, h2, sub_zero]
  have hrm : MeromorphicAt (rankOneNormalizingScalar Λ E) 1 :=
    meromorphicOn_univ.mp (meromorphicNFOn_toMeromorphicNFOn _ _).meromorphicOn 1
  obtain ⟨g, hg, hg0, hgr⟩ := (meromorphicOrderAt_eq_int_iff hrm).mp hrord
  refine ⟨g 1, hg0, ?_⟩
  have hgne : ∀ᶠ z in 𝓝[≠] (1 : ℂ), g z ≠ 0 :=
    (hg.continuousAt.eventually_ne hg0).filter_mono nhdsWithin_le_nhds
  have hprod : (fun z => g z * G z) =ᶠ[𝓝[≠] (1 : ℂ)] fun z => (z - 1) * M z := by
    filter_upwards [hgr, hEq, hgne, self_mem_nhdsWithin] with z hz hzE hzg hz1
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hr : rankOneNormalizingScalar Λ E z = (z - 1)⁻¹ * g z := by
      rw [hz, zpow_neg_one, smul_eq_mul]
    have hrne : rankOneNormalizingScalar Λ E z ≠ 0 := by
      rw [hr]
      exact mul_ne_zero (inv_ne_zero hz1') hzg
    have hM : M z = rankOneNormalizingScalar Λ E z * G z := by
      have hdiv : M z / rankOneNormalizingScalar Λ E z = G z := hzE
      rw [← hdiv, mul_div_cancel₀ _ hrne]
    rw [hM, hr]
    field_simp
  have ht : Filter.Tendsto (fun z => g z * G z) (𝓝[≠] (1 : ℂ)) (𝓝 (g 1 * G 1)) :=
    (hg.continuousAt.mul hG.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  exact ht.congr' hprod

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- **Residue of the block-swap integral at `z = 1`.** Under the hypotheses of
`blockSwapCompletedNormalizedValue_removableSingularities_standard`, with the unitarity of the
central character of `T` replaced by triviality of `T` and `T'` on the split components of their
centres, its conclusion holds with one more innermost conjunct: if `r = t` and `T` realizes the
contragredient of `T'`, then `(z - 1) M(z)` tends, as `z → 1`, to `c` times the value at `1` of
the normal form of the completed normalization `M / r`, for some `c ≠ 0`. -/
theorem blockSwapIntegral_residue_at_one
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
                (standardBlockSwapCompletedNormalizedValue e S dR dC aR aC M Λ) ∧
              ((∃ hrt : r = t, OperatorRealization.IsContragredientOf (n := t + 1)
                  (hrt ▸ T.realization) T'.realization) →
                ∃ c : ℂ, c ≠ 0 ∧ HasResidueAt M 1 (c * toMeromorphicNFOn
                  (standardBlockSwapCompletedNormalizedValue e S dR dC aR aC M Λ) Set.univ 1)) := by
  have hT : HasUnitaryCentralCharacter T := cuspidalSplitCentreUnitaryCentralCharacter F r T hsT
  obtain ⟨bR, bR', bC, bC', hbC, hbC', esR, esC, e₀, e₁, dR, dC, hparR, hparC, he₀, he₁, hrest⟩ :=
    blockSwapCompletedNormalizedValue_removableSingularities_standard D Dd hloc hT hT' e S hD hP₂
      hDd hI hA hφ hsph hspan hπ₁ hπ₁simple hπ₂ hπ₂simple μS hμS μ aR aC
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

end Langlands.Global.CuspidalPairEisenstein
