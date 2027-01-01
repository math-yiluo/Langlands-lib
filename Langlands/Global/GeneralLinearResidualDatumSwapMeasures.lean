import Langlands.Global.GeneralLinearResidualDatumRegularEvaluation

/-! # Separating positive measures from local swap operators at zero -/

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

local notation "Nv" => (r + 1 + (r + 1))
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
  {π : ∀ i : Index F, Blocks (placeField i) (blockShape r r)}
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

/-- The factors comparing the measures in the adelic cell with the local
measures, including the scaling in each infinite inversion coordinate. -/
def swapMeasureFactor (S : Finset (FinitePlace F))
    (μS : ∀ v : S, Measure (Rect v.1)) [∀ v, (μS v).IsAddHaarMeasure]
    (μ : ∀ i : Index F, AdditiveHaarMeasure (placeField i)) (κ : Index F → ℝ≥0) : ℝ :=
  (jointCellFactor r r μ : ℝ) * (∏ v, (padicBlockSwapMeasureRatio v.1 (μS v) : ℝ)) *
    ∏ i, (κ i : ℝ) ^ Fintype.card
      (NormalizedIntertwining.InversionCoordinates (blockShape r r) LocalJacquet.swapBlocks)

omit [CompactSpace (AdeleQuotient F)] in
theorem swapMeasureFactor_pos (S : Finset (FinitePlace F))
    (μS : ∀ v : S, Measure (Rect v.1)) [∀ v, (μS v).IsAddHaarMeasure]
    (μ : ∀ i : Index F, AdditiveHaarMeasure (placeField i)) {κ : Index F → ℝ≥0}
    (hk : ∀ i, 0 < κ i) : 0 < swapMeasureFactor S μS μ κ := by
  unfold swapMeasureFactor
  exact mul_pos (mul_pos (NNReal.coe_pos.mpr (jointCellFactor_pos μ))
    (Finset.prod_pos fun v _ => NNReal.coe_pos.mpr (padicBlockSwapMeasureRatio_pos v.1 (μS v))))
    (Finset.prod_pos fun i _ => pow_pos (NNReal.coe_pos.mpr (hk i)) _)

/-- The normalized finite value at zero, including the representative correction
`c`, returned in the original order of the two coefficient spaces. -/
def signedSwapFiniteAtZero (v : FinitePlace F) (Q : FinFamily v) (c : ℂ)
    (y : FiniteLocalGL F Nv v) (f : (padicData v).ShahidiSourceSpace hm hn 0 (π₁ v) (π₂ v)) :
    PairSpace D Dd v :=
  (c / Q.denAt (Langlands.NormalizedIntertwining.balancedTwoBlockParameter 0)) •
    pairFlip.symm (padicNormalizedValue v (D.localFactor v).obj (Dd.localFactor v).obj
      (padicSmooth v (D.localFactor v)) (padicSmooth v (Dd.localFactor v)) Q 0 y f)

/-- The infinite normalized operator in the open cell at zero. -/
def swapInfiniteAtZero (i : Index F) (ρ : Blocks (placeField i) (blockShape r r))
    (P : MeromorphicFamily
      (B' := NormalizedIntertwining.permutedShape (blockShape r r) LocalJacquet.swapBlocks) ρ
      (permutedBlocks (B := blockShape r r) LocalJacquet.swapBlocks ρ) id
      (NormalizedIntertwining.permutedParameter (B := blockShape r r) LocalJacquet.swapBlocks))
    (f : inducedKFinite ρ (placeParameter r r 0)) :
    inducedKFinite (permutedBlocks (B := blockShape r r) LocalJacquet.swapBlocks ρ)
      (NormalizedIntertwining.permutedParameter (B := blockShape r r) LocalJacquet.swapBlocks
        (placeParameter r r 0)) :=
  (P.den (placeParameter r r 0))⁻¹ • openCellNumerator P (placeParameter r r 0) f

/-- The joint sum of local values, with the signs and denominators applied
place by place. -/
def swapOperatorSum (S : Finset (FinitePlace F))
    (Q : ∀ v : S, FinFamily v.1)
    (P : ∀ i, MeromorphicFamily
      (B' := NormalizedIntertwining.permutedShape (blockShape r r) LocalJacquet.swapBlocks) (π i)
      (permutedBlocks (B := blockShape r r) LocalJacquet.swapBlocks (π i)) id
      (NormalizedIntertwining.permutedParameter (B := blockShape r r) LocalJacquet.swapBlocks))
    (cf : S → ℂ) (g : AdelicGL F N) {d : ℕ}
    (Λf : Fin d → (⨂[ℂ] v : S, PairSpace D Dd v.1) →ₗ[ℂ] PairFinite T (dualRealization T'))
    (f_fin : Fin d → ∀ v : S, (padicData v.1).ShahidiSourceSpace hm hn 0 (π₁ v.1) (π₂ v.1))
    (f_inf : Fin d → ∀ i, inducedKFinite (π i) (placeParameter r r 0)) : ℂ :=
  blockSwapNormalizedJointSum e₀ e₁ D Dd S 0 g Λf
    (fun j v => signedSwapFiniteAtZero D Dd v.1 (Q v) (cf v) (padicBlockSwapPoint v.1 0 g)
      (padicFlatShift D Dd v.1 0 0 (f_fin j v)))
    (fun j i => swapInfiniteAtZero i (π i) (P i) (flatTransport
      (compactPictureParameterIndependenceFor (placeField i)) (π i)
      (placeParameter r r 0) (placeParameter r r 0) (f_inf j i)))

private theorem collect_factors (J H c k u v w : ℂ) :
    J * (H * (c * k * w)) / (u * v) = J * H * k * (c / u * v⁻¹ * w) := by
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Explicit separation of the measure factors. The identity holds with
Lean's total division, so no nonvanishing is needed for this step. -/
theorem blockSwapGlobalNormalizedValue_zero (S : Finset (FinitePlace F))
    (μS : ∀ v : S, Measure (Rect v.1)) [∀ v, (μS v).IsAddHaarMeasure]
    (μ : ∀ i : Index F, AdditiveHaarMeasure (placeField i)) (κ : Index F → ℝ≥0)
    (Q : ∀ v : S, FinFamily v.1)
    (P : ∀ i, MeromorphicFamily
      (B' := NormalizedIntertwining.permutedShape (blockShape r r) LocalJacquet.swapBlocks) (π i)
      (permutedBlocks (B := blockShape r r) LocalJacquet.swapBlocks (π i)) id
      (NormalizedIntertwining.permutedParameter (B := blockShape r r) LocalJacquet.swapBlocks))
    (cf : S → ℂ) (g : AdelicGL F N) {d : ℕ}
    (Λf : Fin d → (⨂[ℂ] v : S, PairSpace D Dd v.1) →ₗ[ℂ] PairFinite T (dualRealization T'))
    (f_fin : Fin d → ∀ v : S, (padicData v.1).ShahidiSourceSpace hm hn 0 (π₁ v.1) (π₂ v.1))
    (f_inf : Fin d → ∀ i, inducedKFinite (π i) (placeParameter r r 0)) :
    blockSwapGlobalNormalizedValue e₀ e₁ D Dd S μS μ Q P cf κ 0 g Λf f_fin f_inf =
      (swapMeasureFactor S μS μ κ : ℂ) * swapOperatorSum e₀ e₁ D Dd S Q P cf g Λf f_fin f_inf := by
  have hsum := blockSwapNormalizedJointSum_smul e₀ e₁ D Dd S 0 g Λf
    (fun j v => finiteBlockSwapNormalizedValues D Dd S Q v 0 (padicBlockSwapPoint v.1 0 g)
      (padicFlatShift D Dd v.1 0 0 (f_fin j v)))
    (fun j i => archimedeanBlockSwapNormalizedOperators P i 0 (flatTransport
      (compactPictureParameterIndependenceFor (placeField i)) (π i)
      (placeParameter r r 0) (placeParameter r r 0) (f_inf j i)))
    (fun v => cf v / (Q v).denAt (Langlands.NormalizedIntertwining.balancedTwoBlockParameter 0))
    (fun i => ((P i).den (placeParameter r r 0))⁻¹)
  rw [Finset.prod_div_distrib, Finset.prod_inv_distrib] at hsum
  refine Eq.trans ?_ (congrArg (fun w : ℂ => (swapMeasureFactor S μS μ κ : ℂ) * w) hsum.symm)
  unfold blockSwapGlobalNormalizedValue swapMeasureFactor
  simp only [determinantTwist_zero, heightPower_zero, Finset.prod_const_one, one_mul,
    Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_pow]
  exact collect_factors _ _ _ _ _ _ _

/-- Only a positive real multiple distinguishes a regular evaluation from
the joint value of the signed local operators. -/
theorem IsRegularSwapEvaluation.exists_operatorSum {S : Finset (FinitePlace F)}
    {φ : AdelicGL F N → ℂ} {g : AdelicGL F N} {x : ℂ}
    (h : IsRegularSwapEvaluation D Dd S φ g x) :
  ∃ (π : ∀ i : Index F, Blocks (placeField i) (blockShape r r))
    (e₀ : ∀ i, (π i (0 : Fin 2)).KFinite ≃ₗ[ℂ] T.placeDensityModels.subspace i)
    (e₁ : ∀ i, (π i (1 : Fin 2)).KFinite ≃ₗ[ℂ] (dualRealization T').placeDensityModels.subspace i)
    (ψv : ∀ v : S, letI := (padicData v.1).topology
      UnitaryAdditiveCharacter (padicField v.1).Carrier)
    (ν : ∀ v : S, LocalFactor.PadicAbelian.SelfDualHaar (padicData v.1) (ψv v))
    (Q : ∀ v : S, FinFamily v.1)
    (P : ∀ i, MeromorphicFamily
      (B' := NormalizedIntertwining.permutedShape (blockShape r r) LocalJacquet.swapBlocks) (π i)
      (permutedBlocks (B := blockShape r r) LocalJacquet.swapBlocks (π i)) id
      (NormalizedIntertwining.permutedParameter (B := blockShape r r) LocalJacquet.swapBlocks))
    (cf : S → ℂ) (d : ℕ)
    (Λf : Fin d → (⨂[ℂ] v : S, PairSpace D Dd v.1) →ₗ[ℂ] PairFinite T (dualRealization T'))
    (f_fin : Fin d → ∀ v : S, (padicData v.1).ShahidiSourceSpace hm hn 0 (π₁ v.1) (π₂ v.1))
    (f_inf : Fin d → ∀ i, inducedKFinite (π i) (placeParameter r r 0)),
    (∀ i k, (π i k).IsIrreducibleAdmissible) ∧
    (∀ i, IsBlockModel T.placeDensityModels i (π i (0 : Fin 2)) (e₀ i)) ∧
    (∀ i, IsBlockModel (dualRealization T').placeDensityModels i (π i (1 : Fin 2)) (e₁ i)) ∧
    (∀ v, IsSwapCharacterFactor D r v.1 (cf v)) ∧
    IsRegularSwapSystem D Dd S ψv ν π (standardPlaceUnits 1 1) Q P 0 ∧
    IsSwapSourceExpansion e₀ e₁ D Dd S φ g Λf f_fin f_inf ∧
    ∃ b : ℝ, 0 < b ∧ x = b * swapOperatorSum e₀ e₁ D Dd S Q P cf g Λf f_fin f_inf := by
  obtain ⟨π,e₀,e₁,μS,hμ,μ,ψv,ν,Q,P,cf,κ,d,Λf,f_fin,f_inf,hirr,he₀,he₁,hcf,hk,hr,hsrc,hx⟩ := h
  refine ⟨π,e₀,e₁,ψv,ν,Q,P,cf,d,Λf,f_fin,f_inf,hirr,he₀,he₁,hcf,hr,hsrc,
    _, swapMeasureFactor_pos S μS μ hk, ?_⟩
  exact hx.trans (blockSwapGlobalNormalizedValue_zero e₀ e₁ D Dd S μS μ κ Q P cf g Λf f_fin f_inf)

end Langlands.Global.GeneralLinearResidual
