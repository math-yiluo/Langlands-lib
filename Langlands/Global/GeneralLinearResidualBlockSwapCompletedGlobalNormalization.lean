import Langlands.Global.GeneralLinearResidualBlockSwapGlobalNormalizedMeromorphy
import Langlands.Global.GeneralLinearResidualBlockSwapArchimedeanReduction
import Langlands.Global.GeneralLinearResidualBlockSwapLineContinuation
import Langlands.Global.GeneralLinearResidualBlockSwapConvergence
import Langlands.Global.GeneralLinearResidualBlockSwapCompletedNormalization

/-! # The completed normalization of the block-swap intertwining integral

The ordinary two-block swap intertwining integral at a standard compact point continues
meromorphically along the line `z λ₁` (`exists_meromorphic_blockSwapStandardIntegral`). On a right
half-plane it is the partial pair Euler-product quotient times a nonzero constant times the
archimedean block-swap integral (`blockSwapStandardIntegral_eq_partialBlockSwapScalar_mul_archimedean`),
and the archimedean block-swap integral is the omitted scalar times the global normalized value
(`blockSwapArchimedeanIntegral_eq_omittedScalar_mul`). Dividing by the completed rank-one
normalizing scalar of the pair (`blockSwapCompletedNormalization_meromorphicEq`), the completed
normalization of the continued integral agrees, as meromorphic germs, with the constant times the
global normalized value, a meromorphic function holomorphic wherever the local normalized
presentations are regular (`meromorphic_blockSwapGlobalNormalizedValue`). This is the global
statement of Lemma III.1 of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22
(1989), for the swap of two cuspidal blocks. See the paired Markdown. -/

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
  {π : ∀ i : Index F, Blocks (placeField i) (blockShape r t)}
  (e₀ : ∀ i, (π i (0 : Fin 2)).KFinite ≃ₗ[ℂ] T.placeDensityModels.subspace i)
  (e₁ : ∀ i, (π i (1 : Fin 2)).KFinite ≃ₗ[ℂ] (dualRealization T').placeDensityModels.subspace i)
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

/-! ### The completed normalization -/

/-- The **completed normalization** of a function `M` of the line parameter: `M z` divided by the
completed rank-one normalizing scalar `rankOneNormalizingScalar Λ E z` of a completed pair
L-function `Λ` and an epsilon factor `E`. -/
def blockSwapCompletedNormalizedValue (M Λ E : ℂ → ℂ) (z : ℂ) : ℂ :=
  M z / rankOneNormalizingScalar Λ E z

omit [CompactSpace (AdeleQuotient F)] in
/-- The omitted scalar of an entire `D` and an entire `E` is meromorphic. -/
theorem meromorphic_blockSwapOmittedScalar {Dn E : ℂ → ℂ} (hD : Differentiable ℂ Dn)
    (hE : Differentiable ℂ E) : Meromorphic (blockSwapOmittedScalar Dn E) := by
  intro z
  unfold blockSwapOmittedScalar
  have h₁ : AnalyticAt ℂ (fun s => Dn (s + 1)) z :=
    (hD.comp (differentiable_id.add_const 1)).analyticAt z
  exact h₁.meromorphicAt.fun_div
    ((hD.analyticAt z).fun_mul (hE.analyticAt z)).meromorphicAt

/-- Under a completed pair L-function `Λ` and a partial pair L-function `L` of the same pair,
the product `omittedPairDenominator` of the omitted local L-factors has a nonzero meromorphic
germ at every point. -/
theorem nonzeroMeromorphic_omittedPairDenominator
    {X : CuspidalSpectralPresentation.{u, u} T} {X' : CuspidalSpectralPresentation.{u, u} T'}
    {hX : HasIrreducibleAdmissibleComponents X} {hX' : HasIrreducibleAdmissibleComponents X'}
    (c : FinitePairLChoice X X' hX hX') {S : Finset (FinitePlace F)}
    (hS : X.exceptional ⊆ S) (hS' : X'.exceptional ⊆ S)
    (dR dR' : {v : InfinitePlace F // v.IsReal} → List RealBlock)
    (dC dC' : {v : InfinitePlace F // v.IsComplex} → List ComplexCharacterData)
    {Λ L : ℂ → ℂ} (hΛ : Meromorphic Λ)
    (hc : c.IsCompletedLFunction (archimedeanPairProduct dR dR' dC dC') Λ)
    (hL : IsPartialPairLFunction X X' hS hS' L) :
    NonzeroMeromorphic (omittedPairDenominator c S dR dR' dC dC') := by
  have hDL := omittedPairDenominator_mul_meromorphicEq_partial c S hS hS' dR dR' dC dC' hΛ hc hL
  have hLm := meromorphicOn_univ.mp hL.1
  obtain ⟨σL, hσL⟩ := exists_partialBlockSwapScalar_eq_div hL
  let z₀ : ℂ := (σL : ℂ) + 1
  have hz₀ : σL < z₀.re := by simp [z₀]
  have hnear : ∀ᶠ z in 𝓝 z₀, σL < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz₀
  have hL₀ : meromorphicOrderAt L z₀ ≠ ⊤ := by
    apply (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hLm z₀)).mpr
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds] with z hz
    exact (hσL z hz).2.1
  have hLu : NonzeroMeromorphic L :=
    ⟨hLm, fun z => hL.1.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ z₀) (Set.mem_univ z) hL₀⟩
  refine FunctionalEquationComparison.nonzeroMeromorphic_of_eventually
    (fun z => (analyticAt_omittedPairDenominator c S dR dR' dC dC' z).meromorphicAt) ?_
  intro z
  filter_upwards [hDL z, hLu.eventually_ne_zero z] with s hEq hs
  exact fun h0 => hs (by rw [← hEq, h0, zero_mul])

/-- **Completed normalization from the two half-plane factorizations.** Let `M` be meromorphic
and equal, for `σ < Re z`, to the partial pair Euler-product quotient times `κ₀` times `A z`, where
`A z` is the omitted scalar of `Dn` and `E` times `Nf z` with `Nf` meromorphic. If `Dn` is entire
with nonzero germs, `E` is entire and nowhere zero, `Λ` is meromorphic and `Dn Λ` agrees with the
partial pair L-function `L` as meromorphic germs, then the completed normalization of `M` agrees
with `κ₀ Nf` as meromorphic germs. -/
theorem blockSwapCompletedNormalizedValue_meromorphicEq_of_eq
    {X : CuspidalSpectralPresentation.{u, u} T} {X' : CuspidalSpectralPresentation.{u, u} T'}
    {S : Finset (FinitePlace F)} {hS : X.exceptional ⊆ S} {hS' : X'.exceptional ⊆ S}
    {Λ L Dn E M A Nf : ℂ → ℂ} (κ₀ : ℂ)
    (hL : IsPartialPairLFunction X X' hS hS' L) (hΛ : Meromorphic Λ)
    (hDn : NonzeroMeromorphic Dn) (hDdiff : Differentiable ℂ Dn) (hEdiff : Differentiable ℂ E)
    (hE0 : ∀ z, E z ≠ 0) (hMm : Meromorphic M) (hNm : Meromorphic Nf)
    (hDL : MeromorphicEq (fun z => Dn z * Λ z) L) {σ : ℝ}
    (hM : ∀ z : ℂ, σ < z.re → M z = partialBlockSwapScalar X X' hS hS' z * κ₀ * A z)
    (hA : ∀ z : ℂ, σ < z.re → A z = blockSwapOmittedScalar Dn E z * Nf z) :
    MeromorphicEq (blockSwapCompletedNormalizedValue M Λ E) (fun z => κ₀ * Nf z) := by
  have hEnz : NonzeroMeromorphic E :=
    FunctionalEquationComparison.nonzeroMeromorphic_of_eventually
      (fun z => (hEdiff.analyticAt z).meromorphicAt)
      (fun z => Filter.Eventually.filter_mono nhdsWithin_le_nhds (Filter.Eventually.of_forall hE0))
  have hRm : Meromorphic (fun z => blockSwapOmittedScalar Dn E z * (κ₀ * Nf z)) := fun z =>
    (meromorphic_blockSwapOmittedScalar hDdiff hEdiff z).fun_mul
      ((analyticAt_const (v := κ₀)).meromorphicAt.fun_mul (hNm z))
  refine blockSwapCompletedNormalization_meromorphicEq hL hΛ hDn hEnz hMm hRm hDL (σ := σ)
    (fun z hz => ?_) (fun z => Filter.EventuallyEq.rfl)
  rw [hM z hz, hA z hz]
  ring

set_option maxHeartbeats 4000000 in
/-- With the normalized presentations of `blockSwapArchimedeanIntegral_eq_omittedScalar_mul` at
the places of `S`, built from the local data of a finite pair factor choice `e`, the global
normalized value is meromorphic in `s`. -/
theorem meromorphic_blockSwapGlobalNormalizedValue_of_factorChoice
    {h : HasIrreducibleAdmissibleComponents D}
    {h₂ : HasIrreducibleAdmissibleComponents P₂}
    {hd : HasIrreducibleAdmissibleComponents Pd}
    {hd₂ : HasIrreducibleAdmissibleComponents Pd₂}
    (e : FinitePairFactorChoice ψ D P₂ Pd Pd₂ h h₂ hd hd₂)
    (S : Finset (FinitePlace F))
    (hI : ∀ v : S, (Dd.localComponent v.1).IsIrreducible)
    (hA : ∀ v : S, (Dd.localComponent v.1).IsAdmissible)
    (Q₀ Q : ∀ v : S, FinFamily v.1)
    (hQ : ∀ v : S, letI := (padicField v.1).canonicalTopologicalData.topology;
          Langlands.NormalizedIntertwining.IsNormalizedPresentationWith.{u, u} (padicField v.1)
            (e.additive v.1) ⟨e.measure v.1, e.measure_spec v.1⟩ (Equiv.swap (0 : Fin 2) 1)
            (twoBlocks v.1) (fun _ _ => e.lPolynomial v.1) (fun _ _ => e.epsilon v.1)
            (Q₀ v) (Q v))
    (P : ∀ i, MeromorphicFamily
      (B' := NormalizedIntertwining.permutedShape (blockShape r t) LocalJacquet.swapBlocks) (π i)
      (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i)) id
      (NormalizedIntertwining.permutedParameter (B := blockShape r t) LocalJacquet.swapBlocks))
    (hadm : ∀ i j, IsAdmissibleGKModule
      ((permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i)) j).gkRep)
    (μS : ∀ v : S, Measure (Rect v.1)) [∀ v, (μS v).IsAddHaarMeasure]
    (μ : ∀ i : Index F, AdditiveHaarMeasure (placeField i))
    (cf : S → ℂ) (κ : Index F → ℝ≥0) (g : AdelicGL F N) {d : ℕ}
    (Λ : Fin d → (⨂[ℂ] v : S, PairSpace D Dd v.1) →ₗ[ℂ] PairFinite T (dualRealization T'))
    (f_fin : Fin d → ∀ v : S, (padicData v.1).ShahidiSourceSpace hm hn 0 (π₁ v.1) (π₂ v.1))
    (f_inf : Fin d → ∀ i, inducedKFinite (π i) (placeParameter r t 0)) :
    Meromorphic (fun s => blockSwapGlobalNormalizedValue e₀ e₁ D Dd S μS μ Q P cf κ s g Λ
        f_fin f_inf) :=
  (meromorphic_blockSwapGlobalNormalizedValue e₀ e₁ D Dd S (fun v => (h v.1).1)
      (fun v => (h v.1).2) hI hA (fun v => e.additive v.1)
      (fun v => ⟨e.measure v.1, e.measure_spec v.1⟩) (fun v _ _ => e.lPolynomial v.1)
      (fun v _ _ => e.epsilon v.1) Q₀ Q hQ P hadm μS μ cf κ g Λ f_fin f_inf).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- **The completed normalization of the block-swap intertwining integral.** Under the hypotheses
of `blockSwapArchimedeanIntegral_eq_omittedScalar_mul`, with the local components of `Dd` at `S`
irreducible and admissible, `D`, `P₂` and `Dd` unramified outside `S`, a section `φ` spherical
outside `S`, admissible permuted archimedean blocks, a completed pair L-function `Λ` of the pair
data of the completion and a partial pair L-function `L` of `D` and `P₂`, there are normalized
presentations `Q v` and `P i` with their certificates, constants `cf v`, `κ i` and `a₁` as in
`blockSwapArchimedeanIntegral_eq_omittedScalar_mul`, a nonzero constant `κ₀` and `σ` such that
for every standard compact point `g` there are flat data and a meromorphic function `M` equal to
the ordinary block-swap integral at `z λ₁` and `g` for `σ < Re z`, whose completed normalization
agrees as meromorphic germs with `κ₀` times the global normalized value at `g`. -/
theorem blockSwapCompletedNormalizedValue_meromorphicEq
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
      ∃ κ₀ : ℝ≥0, κ₀ ≠ 0 ∧ ∃ σ : ℝ, ∀ g ∈ standardCompactPoints F N,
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
  obtain ⟨σI, hint⟩ := exists_integrable_blockSwapTwistedKernel hφ
  obtain ⟨σM, hMline⟩ := exists_meromorphic_blockSwapStandardIntegral F r t hφ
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
  have hk' : GeneralLinearGroupPoints.adelicHomeomorph F N g ∈ PrimitiveAdelicHeight.standardCompact F N := hg
  have hgint : ∀ w ∉ S, Oneplace.comp F N w (GeneralLinearGroupPoints.adelicHomeomorph F N g) ∈
      FiniteAdelicGL.localIntegral F N w := fun w _ =>
    Oneplace.comp_mem_localIntegral_of_mem_standardCompact w hk'
  obtain ⟨d, f_fin, Λf, f_inf, hval⟩ :=
    hfac (GeneralLinearGroupPoints.adelicHomeomorph F N g) hgint
  obtain ⟨M, hMm, hMeq⟩ := hMline g hg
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
      (hint z hzI ⟨GeneralLinearGroupPoints.adelicHomeomorph F N g, hk'⟩)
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
      (hint z (lt_of_le_of_lt (le_max_left _ _) hz₂)
        ⟨GeneralLinearGroupPoints.adelicHomeomorph F N g, hk'⟩)
  exact blockSwapCompletedNormalizedValue_meromorphicEq_of_eq ((κ₀ : ℝ) : ℂ) hL hΛ hDnz
    (fun z => (hDan z).differentiableAt) (fun z => (hEan z).1.differentiableAt)
    (fun z => (hEan z).2) hMm hNm hDL hMfact hAfact

end Langlands.Global.CuspidalPairEisenstein
