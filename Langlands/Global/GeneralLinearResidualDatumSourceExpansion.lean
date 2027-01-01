import Langlands.Global.GeneralLinearResidualBlockSwapGlobalNormalization

/-! # Keeping the source tensors and the central character in the block-swap formula -/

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
open private padicSmooth modulusScaling from
  Langlands.Global.Factors.CuspidalPairEisensteinPadicSemilocalIntertwining

variable {F : Type} [Field F] [NumberField F] {r t : ℕ}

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
  FinitePairLChoice)
open Langlands.NormalizedIntertwining.Archimedean (realParameterSystem complexParameterSystem)
open RankinSelbergGlobal (rectangleMeasure)

variable {Td : CuspidalOperatorRealization F r} {Td₂ : CuspidalOperatorRealization F t}
  {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles F)}
  {P₂ : CuspidalSpectralPresentation.{0, 0} T'} {Pd : CuspidalSpectralPresentation.{0, 0} Td}
  {Pd₂ : CuspidalSpectralPresentation.{0, 0} Td₂}

/-- The finite scalar for the change of Weyl representative, in terms of the first
block's central character. -/
def IsSwapCharacterFactor (t : ℕ) (v : FinitePlace F) (c : ℂ) : Prop :=
  letI := (padicData v).topology
  ∃ ω : (padicField v).Carrierˣ →* ℂˣ, Classification.HasScalarCharacter
    (SmoothRep.representation (canonRep v (r + 1) (D.localFactor v).obj
      (padicSmooth v (D.localFactor v)))) GeneralLinear.scalar ω ∧
    c = ((ω (-1) : ℂ) ^ (t + 1))⁻¹

theorem IsSwapCharacterFactor.sq {v : FinitePlace F} {c : ℂ}
    (hc : IsSwapCharacterFactor D t v c) : c ^ 2 = 1 := by
  obtain ⟨ω, -, rfl⟩ := hc
  rw [inv_pow, ← pow_mul, mul_comm, pow_mul, ← Units.val_pow_eq_pow_val, ← map_pow]
  simp

/-- Expansion of the input section at the base point used in the local
integrals. The zero-parameter flat transports are kept on both sides of the
intertwining calculation. -/
def IsSwapSourceExpansion (S : Finset (FinitePlace F)) (φ : AdelicGL F N → ℂ)
    (g : AdelicGL F N) {d : ℕ}
    (Λ : Fin d → (⨂[ℂ] v : S, PairSpace D Dd v.1) →ₗ[ℂ] PairFinite T (dualRealization T'))
    (f_fin : Fin d → ∀ v : S, (padicData v.1).ShahidiSourceSpace hm hn 0 (π₁ v.1) (π₂ v.1))
    (f_inf : Fin d → ∀ i, inducedKFinite (π i) (placeParameter r t 0)) : Prop :=
  ∀ (y : ∀ v : S, FiniteLocalGL F Nv v.1)
    (g' : ∀ i : Index F, Langlands.GeneralLinear N (placeField i)),
    φ (blockSemilocal r t S y * jointInclusion N g' * blockSwapFiniteBase r t S g) =
      ∑ j, jointTransport (fun _ => placeParameter r t 0) (cuspidalJointRealization e₀ e₁)
        (Λ j (PiTensorProduct.tprod ℂ fun v =>
          (padicData v.1).shahidiSourceEval hm hn 0 (π₁ v.1) (π₂ v.1)
            (padicFlatShift D Dd v.1 0 0 (f_fin j v)) (y v)) ⊗ₜ
          PiTensorProduct.tprod ℂ fun i =>
            flatTransport (compactPictureParameterIndependenceFor (placeField i)) (π i)
              (placeParameter r t 0) (placeParameter r t 0) (f_inf j i)) g'

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 16000000 in
/-- The local comparison with its specified central character factor. -/
private theorem exists_swapCharacterComparison
    {h : HasIrreducibleAdmissibleComponents D}
    {h₂ : HasIrreducibleAdmissibleComponents P₂}
    {hd : HasIrreducibleAdmissibleComponents Pd}
    {hd₂ : HasIrreducibleAdmissibleComponents Pd₂}
    (e : FinitePairFactorChoice ψ D P₂ Pd Pd₂ h h₂ hd hd₂)
    (S : Finset (FinitePlace F))
    (hI : ∀ v : S, (Dd.localComponent v.1).IsIrreducible)
    (hA : ∀ v : S, (Dd.localComponent v.1).IsAdmissible)
    (μS : ∀ v : S, Measure (Rect v.1)) [∀ v, (μS v).IsAddHaarMeasure]
    (hμS : ∀ v : S, HEq (μS v) (@RankinSelberg.rectangularMeasure _ _
      (padicField v.1).canonicalTopologicalData.topology
      (@borel _ (padicField v.1).canonicalTopologicalData.topology) (e.measure v.1) (t + 1) (r + 1)))
    (v : S) : ∃ (Q₀ Q : FinFamily v.1) (cf : ℂ) (a : ℝ),
      (letI := (padicData v.1).topology;
        Langlands.NormalizedIntertwining.IsNormalizedPresentationWith.{0, 0} (padicField v.1)
          (e.additive v.1) ⟨e.measure v.1, e.measure_spec v.1⟩ (Equiv.swap (0 : Fin 2) 1)
          (twoBlocks v.1) (fun _ _ => e.lPolynomial v.1) (fun _ _ => e.epsilon v.1) Q₀ Q) ∧
      IsSwapCharacterFactor D t v.1 cf ∧ ∀ s : ℂ, a < s.re →
      Q.IsRegularAt (Langlands.NormalizedIntertwining.balancedTwoBlockParameter s) ∧
      ∀ (f : (padicData v.1).shahidiSourceDomain hm hn s (π₁ v.1) (π₂ v.1) (μS v))
        (y : FiniteLocalGL F Nv v.1),
        (finiteBlockSwapNormalizingDenominator e v.1 s *
          Q.denAt (Langlands.NormalizedIntertwining.balancedTwoBlockParameter s)) •
          pairFlip.symm ((padicData v.1).shahidiTargetEval hm hn s (π₁ v.1) (π₂ v.1)
            ((padicData v.1).shahidiIntertwining hm hn s (π₁ v.1) (π₂ v.1)
              (modulusScaling v.1 (μS v)) (padicSmooth v.1 (D.localFactor v.1))
              (padicSmooth v.1 (Dd.localFactor v.1)) f) y) =
        (cf * finiteBlockSwapNormalizingNumerator e v.1 s) •
          pairFlip.symm (padicNormalizedValue v.1 (D.localFactor v.1).obj (Dd.localFactor v.1).obj
            (padicSmooth v.1 (D.localFactor v.1)) (padicSmooth v.1 (Dd.localFactor v.1)) Q s y f.val) := by
  let := (padicData v.1).topology
  obtain ⟨Q₀,Q,_,a,hQ,_,hreg⟩ := exists_localFactor_blockSwap_normalizedValue D e Dd v.1
    (hI v) (hA v) (μS v) (hμS v)
  obtain ⟨ω₀,hω₀⟩ := exists_hasScalarCharacter_canonRep D v.1 (h v.1).1 (h v.1).2
  obtain ⟨ω₁,hω₁⟩ := exists_hasScalarCharacter_canonRep Dd v.1 (hI v) (hA v)
  have hω : ∀ i : Fin 2, Classification.HasScalarCharacter ((twoBlocks v.1) i).representation
      GeneralLinear.scalar (![ω₀,ω₁] i) := by
    intro i
    fin_cases i
    · exact hω₀
    · exact hω₁
  obtain ⟨b,hb⟩ := exists_localFactor_blockSwap_normalized D Dd v.1 (e.additive v.1)
    ⟨e.measure v.1, e.measure_spec v.1⟩ ![ω₀,ω₁] (fun _ _ => e.lPolynomial v.1)
    (fun _ _ => e.epsilon v.1) Q₀ Q hω hQ (μS v) (hμS v)
  refine ⟨Q₀,Q,((ω₀ (-1) : ℂ) ^ (t + 1))⁻¹,max a b,hQ,⟨ω₀,hω₀,rfl⟩,?_⟩
  intro s hs
  refine ⟨(hreg s ((le_max_left a b).trans_lt hs)).1, ?_⟩
  unfold finiteBlockSwapNormalizingDenominator finiteBlockSwapNormalizingNumerator
  exact hb s ((le_max_right a b).trans_lt hs)

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 16000000 in
/-- A factorization with the same flat data for the original section and the
normalized integral, and with the finite scalars specified. -/
theorem exists_swapSourceExpansion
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
      ∀ g : AdelicGL F N, (∀ w ∉ S, comp F N w g ∈ localIntegral F N w) →
        ∃ (d : ℕ) (f_fin : Fin d → ∀ v : S,
            (padicData v.1).ShahidiSourceSpace hm hn 0 (π₁ v.1) (π₂ v.1))
          (Λ : Fin d → (⨂[ℂ] v : S, PairSpace D Dd v.1) →ₗ[ℂ] PairFinite T (dualRealization T'))
          (f_inf : Fin d → ∀ i, inducedKFinite (π i) (placeParameter r t 0)),
          IsSwapSourceExpansion e₀ e₁ D Dd S φ g Λ f_fin f_inf ∧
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
  have hfin := exists_swapCharacterComparison D Dd e S hI hA μS hμS
  choose Q₀ Q cf af hQ using hfin
  obtain ⟨P, c, κ, hPc, hPs⟩ := exists_archimedean_blockSwap_regular_cleared
    standardPlaceSystem differentiable_standardPlaceSystem_pairEpsilon
    standardPlaceSystem_pairL_denominator_ne_zero (standardPlaceUnits aR aC) hP μ
  have hcl := blockSwapArchimedeanIntegral_flat_cleared e₀ e₁ D Dd S μS μ hJ
    (max (∑ v, |af v|) c)
    (fun v s => finiteBlockSwapNormalizingDenominator e v.1 s *
      (Q v).denAt (Langlands.NormalizedIntertwining.balancedTwoBlockParameter s))
    (fun v s => cf v * finiteBlockSwapNormalizingNumerator e v.1 s)
    (finiteBlockSwapNormalizedValues D Dd S Q)
    (fun v s hs f y => by
      have hs' : af v < s.re := BlockSwapCleared.lt_of_sum_abs_lt af v
        (lt_of_le_of_lt (le_max_left _ _) hs)
      have hY := ((hQ v).2.2 s hs').2 f y
      exact hY)
    (fun i s => archimedeanBlockSwapNormalizingDenominator standardPlaceSystem
        (standardPlaceParams dR dC) (standardPlaceUnits aR aC) i s *
      (P i).den (placeParameter r t s))
    (fun i s => ((κ i : ℝ) : ℂ) ^ Fintype.card
        (NormalizedIntertwining.InversionCoordinates (blockShape r t) LocalJacquet.swapBlocks) *
      archimedeanBlockSwapNormalizingNumerator standardPlaceSystem (standardPlaceParams dR dC) i s)
    (archimedeanBlockSwapNormalizedOperators P)
    (fun i s hs A hA f => by
      have hZ := (hPs s (lt_of_le_of_lt (le_max_right _ _) hs) i).2 A hA f
      exact hZ)
  obtain ⟨a₂, ha₂⟩ := hcl
  let a₁ := max a₂ (max (∑ v, |af v|) c)
  have hreg : ∀ s : ℂ, a₁ < s.re →
      (∀ v : S, (Q v).IsRegularAt (Langlands.NormalizedIntertwining.balancedTwoBlockParameter s)) ∧
      ∀ i, (P i).IsRegularAt (placeParameter r t s) := by
    intro s hs
    have hs₀ : max (∑ v, |af v|) c < s.re := lt_of_le_of_lt (le_max_right _ _) hs
    exact ⟨fun v => ((hQ v).2.2 s (BlockSwapCleared.lt_of_sum_abs_lt af v
      (lt_of_le_of_lt (le_max_left _ _) hs₀))).1,
      fun i => (hPs s (lt_of_le_of_lt (le_max_right _ _) hs₀) i).1⟩
  have hA' := exists_isIntertwiningIntegral_archimedeanBlockSwapIntertwiningOperator
    standardPlaceSystem (standardPlaceUnits aR aC) (fun i => (hPc i).1) μ κ
    (fun i => (hPc i).2.2)
  obtain ⟨cA, hcA⟩ := hA'
  have hR' := exists_archimedeanBlockSwapNormalizingDenominator_ne_zero (r := r) (t := t)
    standardPlaceSystem (standardPlaceParams dR dC) (standardPlaceUnits aR aC)
    standardPlaceSystem_pairL_denominator_ne_zero
  obtain ⟨cR, hcR⟩ := hR'
  obtain ⟨cF, hcF⟩ := exists_finiteBlockSwapNormalizingDenominator_ne_zero e S
  refine ⟨Q₀, Q, cf, P, κ, max a₁ (max cA (max cR cF)),
    fun v => ⟨(hQ v).1, (hQ v).2.1⟩, hPc,
    fun s hs => hreg s (lt_of_le_of_lt (le_max_left _ _) hs), fun g hg => ?_⟩
  obtain ⟨d, f_fin, Λ, f_inf, hfl⟩ := ha₂ g
  refine ⟨d, f_fin, Λ, f_inf, ?_, fun s hs hi => ?_⟩
  · intro y g'
    have hx := (hfl 0).1 y g'
    simpa only [twisted_zero, determinantTwist_zero, heightPower_zero, Finset.prod_const_one,
      one_mul] using hx
  have hs₁ : a₁ < s.re := lt_of_le_of_lt (le_max_left _ _) hs
  have hs₂ : max cA (max cR cF) < s.re := lt_of_le_of_lt (le_max_right _ _) hs
  have hsA : cA < s.re := lt_of_le_of_lt (le_max_left _ _) hs₂
  have hs₃ : max cR cF < s.re := lt_of_le_of_lt (le_max_right _ _) hs₂
  have hsR : cR < s.re := lt_of_le_of_lt (le_max_left _ _) hs₃
  have hsF : cF < s.re := lt_of_le_of_lt (le_max_right _ _) hs₃
  obtain ⟨_hmem, hII⟩ := (hfl s).2 ((le_max_left _ _).trans_lt hs₁)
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

end Langlands.Global.GeneralLinearResidual
