import Langlands.Global.GeneralLinearResidualBlockSwapNormalizingRatios
import Langlands.Global.GeneralLinearResidualBlockSwapSemilocalIntegrability
import Langlands.Global.GeneralLinearResidualBlockSwapIntertwiningIntegrals
import Langlands.Global.GeneralLinearResidualBlockSwapOneplaceIntegral

/-! # The archimedean block-swap integral as the omitted scalar times a normalized value

With the standard parameter systems at the infinite places, the normalized factorization
`blockSwapArchimedeanIntegral_normalized` writes the product of all normalizing denominators and
of the denominators of the normalized presentations times the archimedean block-swap integral as
explicit scalars times all normalizing numerators times the normalized sum. Dividing by the
denominators on a right half-plane, where none of them vanishes, and identifying the product of
the local normalizing ratios with the omitted scalar of the completed pair data
(`blockSwapNormalizingRatios_eq_omittedScalar`), the archimedean block-swap integral is the
omitted scalar times `blockSwapGlobalNormalizedValue`
(`blockSwapArchimedeanIntegral_eq_omittedScalar_mul`). The integrability and intertwining
hypotheses of the normalized factorization are discharged by
`integrable_blockSwapTwistedKernel_archimedeanMatrix_add_localMatricesHom` and
`exists_isIntertwiningIntegral_archimedeanBlockSwapIntertwiningOperator`. This is the global
normalization step in the proof of Lemma III.1 of Mœglin–Waldspurger, *Le spectre résiduel de
GL(n)*, Ann. Sci. ÉNS 22 (1989). See the paired Markdown. -/
noncomputable section

universe u

open scoped TensorProduct Classical ENNReal NNReal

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
  FinitePairLChoice)
open Langlands.NormalizedIntertwining.Archimedean (realParameterSystem complexParameterSystem)
open RankinSelbergGlobal (rectangleMeasure)

variable {Td : CuspidalOperatorRealization F r} {Td₂ : CuspidalOperatorRealization F t}
  {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles F)}
  {P₂ : CuspidalSpectralPresentation.{u, u} T'} {Pd : CuspidalSpectralPresentation.{u, u} Td}
  {Pd₂ : CuspidalSpectralPresentation.{u, u} Td₂}

/-! ### The global normalized value -/

/-- The **global normalized block-swap value** at `s` and `g`: the scalar of the normalized
factorization of the archimedean block-swap integral divided by the denominators of the normalized
presentations, namely `jointCellFactor r t μ` times the product over `S` of the determinant
characters at `padicBlockSwapPoint v 0 g` and the measure ratios, times `heightPower`, times the
product of the constants `cf v` and `κ i ^ #inv`, times `blockSwapFlatNormalizedSum` of the
normalized values of `Q` and operators of `P`, divided by the product of the denominators of the
`Q v` at the balanced parameter of `s` and of the `P i` at `placeParameter r t s`. -/
def blockSwapGlobalNormalizedValue (S : Finset (FinitePlace F))
    (μS : ∀ v : S, Measure (Rect v.1)) [∀ v, (μS v).IsAddHaarMeasure]
    (μ : ∀ i : Index F, AdditiveHaarMeasure (placeField i))
    (Q : ∀ v : S, FinFamily v.1)
    (P : ∀ i, MeromorphicFamily
      (B' := NormalizedIntertwining.permutedShape (blockShape r t) LocalJacquet.swapBlocks) (π i)
      (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i)) id
      (NormalizedIntertwining.permutedParameter (B := blockShape r t) LocalJacquet.swapBlocks))
    (cf : S → ℂ) (κ : Index F → ℝ≥0) (s : ℂ) (g : AdelicGL F N) {d : ℕ}
    (Λ : Fin d → (⨂[ℂ] v : S, PairSpace D Dd v.1) →ₗ[ℂ] PairFinite T (dualRealization T'))
    (f_fin : Fin d → ∀ v : S, (padicData v.1).ShahidiSourceSpace hm hn 0 (π₁ v.1) (π₂ v.1))
    (f_inf : Fin d → ∀ i, inducedKFinite (π i) (placeParameter r t 0)) : ℂ :=
  ((jointCellFactor r t μ : ℝ) : ℂ) *
      (((∏ v : S, (determinantTwist (r := r) (t := t) v.1 s
            (padicBlockSwapPoint v.1 0 g) : ℂ)) *
          ∏ v : S, ((padicBlockSwapMeasureRatio v.1 (μS v) : ℝ) : ℂ)) *
        (heightPower F r t s (blockSwapFiniteBase r t S g) *
          (((∏ v, cf v) * ∏ i, ((κ i : ℝ) : ℂ) ^ Fintype.card
              (NormalizedIntertwining.InversionCoordinates (blockShape r t)
                LocalJacquet.swapBlocks)) *
            blockSwapFlatNormalizedSum e₀ e₁ D Dd S
              (finiteBlockSwapNormalizedValues D Dd S Q)
              (archimedeanBlockSwapNormalizedOperators P) s g Λ f_fin f_inf))) /
    ((∏ v, (Q v).denAt (Langlands.NormalizedIntertwining.balancedTwoBlockParameter s)) *
      ∏ i, (P i).den (placeParameter r t s))

/-- Clearing the four denominators of the normalized factorization. -/
theorem BlockSwapGlobal.eq_mul_div {FD QD AD PD FN AN CF K I J Dt H X : ℂ}
    (hFD : FD ≠ 0) (hQD : QD ≠ 0) (hAD : AD ≠ 0) (hPD : PD ≠ 0)
    (h : FD * QD * (AD * PD) * I = J * (Dt * (H * (CF * FN * (K * AN) * X)))) :
    I = AN / AD * (FN / FD) * (J * (Dt * (H * (CF * K * X))) / (QD * PD)) := by
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hFD hQD) (mul_ne_zero hAD hPD))
  rw [h]
  field_simp

set_option backward.isDefEq.respectTransparency true in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- **The archimedean block-swap integral is the omitted scalar times the global normalized
value.** With the standard parameter systems at the infinite places, under the hypotheses of
`blockSwapArchimedeanIntegral_normalized` and for a section `φ` spherical outside `S`, there are
normalized presentations `Q v` at the places of `S` and `P i` at the infinite places, with their
certificates and nonzero constants `cf v`, positive constants `κ i` with
`μ i = κ i • μ_{ψ_{a i}}`, and `a₁`, such that for `Re s > a₁` all `Q v` and `P i` are regular,
and for every `g` integral outside `S` there are flat data such that for every `s` with
`a₁ < Re s` at which the block-swap kernel at `g` is integrable,
`blockSwapArchimedeanIntegral r t S φ s g` is the omitted scalar of the pair data at `s` times
`blockSwapGlobalNormalizedValue`. -/
theorem blockSwapArchimedeanIntegral_eq_omittedScalar_mul
    {h : HasIrreducibleAdmissibleComponents D}
    {h₂ : HasIrreducibleAdmissibleComponents P₂}
    {hd : HasIrreducibleAdmissibleComponents Pd}
    {hd₂ : HasIrreducibleAdmissibleComponents Pd₂}
    (e : FinitePairFactorChoice ψ D P₂ Pd Pd₂ h h₂ hd hd₂)
    (S : Finset (FinitePlace F))
    (hI : ∀ v : S, (Dd.localComponent v.1).IsIrreducible)
    (hA : ∀ v : S, (Dd.localComponent v.1).IsAdmissible)
    {φ : AdelicGL F N → ℂ} (hφ : IsSection T T' φ) (hsph : IsSphericalOutside F r t S φ)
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
      (P₀ i) (P' i)) :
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
      ∀ g : AdelicGL F N, (∀ w ∉ S, comp F N w g ∈ localIntegral F N w) →
        ∃ (d : ℕ) (f_fin : Fin d → ∀ v : S,
            (padicData v.1).ShahidiSourceSpace hm hn 0 (π₁ v.1) (π₂ v.1))
          (Λ : Fin d → (⨂[ℂ] v : S, PairSpace D Dd v.1) →ₗ[ℂ] PairFinite T (dualRealization T'))
          (f_inf : Fin d → ∀ i, inducedKFinite (π i) (placeParameter r t 0)),
          ∀ s : ℂ, a₁ < s.re →
            Integrable (blockSwapTwistedKernel φ s g) (rectangleMeasure F (t + 1) (r + 1)) →
            blockSwapArchimedeanIntegral r t S φ s g =
              blockSwapOmittedScalar
                  (omittedPairDenominator (FinitePairLChoice.ofFactorChoice e) S
                    (fun v => dR v 0) (fun v => (dR v 1).map realParameterSystem.dual)
                    (fun v => dC v 0) (fun v => (dC v 1).map complexParameterSystem.dual))
                  (completedPairEpsilonProduct e S
                    (fun v => dR v 0) (fun v => (dR v 1).map realParameterSystem.dual)
                    (fun v => dC v 0) (fun v => (dC v 1).map complexParameterSystem.dual) aR aC) s *
                blockSwapGlobalNormalizedValue e₀ e₁ D Dd S μS μ Q P cf κ s g Λ f_fin f_inf := by
  have hnorm := blockSwapArchimedeanIntegral_normalized e₀ e₁ D Dd e S hI hA μS hμS μ hJ
    standardPlaceSystem differentiable_standardPlaceSystem_pairEpsilon
    standardPlaceSystem_pairL_denominator_ne_zero (standardPlaceUnits aR aC) hP
  obtain ⟨Q₀, Q, cf, P, κ, a₁, hQ, hPc, hreg, hfac⟩ := hnorm
  have hA' := exists_isIntertwiningIntegral_archimedeanBlockSwapIntertwiningOperator
    standardPlaceSystem (standardPlaceUnits aR aC) (fun i => (hPc i).1) μ κ
    (fun i => (hPc i).2.2)
  obtain ⟨cA, hcA⟩ := hA'
  have hR' := exists_archimedeanBlockSwapNormalizingDenominator_ne_zero (r := r) (t := t)
    standardPlaceSystem (standardPlaceParams dR dC) (standardPlaceUnits aR aC)
    standardPlaceSystem_pairL_denominator_ne_zero
  obtain ⟨cR, hcR⟩ := hR'
  obtain ⟨cF, hcF⟩ := exists_finiteBlockSwapNormalizingDenominator_ne_zero e S
  refine ⟨Q₀, Q, cf, P, κ, max a₁ (max cA (max cR cF)), hQ, hPc,
    fun s hs => hreg s (lt_of_le_of_lt (le_max_left _ _) hs), fun g hg => ?_⟩
  obtain ⟨d, f_fin, Λ, f_inf, hfl⟩ := hfac g
  refine ⟨d, f_fin, Λ, f_inf, fun s hs hi => ?_⟩
  have hs₁ : a₁ < s.re := lt_of_le_of_lt (le_max_left _ _) hs
  have hs₂ : max cA (max cR cF) < s.re := lt_of_le_of_lt (le_max_right _ _) hs
  have hsA : cA < s.re := lt_of_le_of_lt (le_max_left _ _) hs₂
  have hs₃ : max cR cF < s.re := lt_of_le_of_lt (le_max_right _ _) hs₂
  have hsR : cR < s.re := lt_of_le_of_lt (le_max_left _ _) hs₃
  have hsF : cF < s.re := lt_of_le_of_lt (le_max_right _ _) hs₃
  obtain ⟨_hmem, hII⟩ := (hfl s).2 hs₁
  have hint := integrable_blockSwapTwistedKernel_archimedeanMatrix_add_localMatricesHom hφ hsph s
    hg (continuous_blockSwapTwistedKernel hφ s g).measurable hi
  have hId := hII hint (fun i => archimedeanBlockSwapIntertwiningOperator P₀ κ i s) (hcA s hsA)
  obtain ⟨hQr, hPr⟩ := hreg s hs₁
  simp only [Finset.prod_mul_distrib] at hId
  rw [← blockSwapNormalizingRatios_eq_omittedScalar e S dR dC aR aC s, Finset.prod_div_distrib,
    Finset.prod_div_distrib]
  exact BlockSwapGlobal.eq_mul_div
    (Finset.prod_ne_zero_iff.mpr fun v _ => hcF s hsF v)
    (Finset.prod_ne_zero_iff.mpr fun v _ => hQr v)
    (Finset.prod_ne_zero_iff.mpr fun i _ => hcR s hsR i)
    (Finset.prod_ne_zero_iff.mpr fun i _ => hPr i) hId

end Langlands.Global.CuspidalPairEisenstein
