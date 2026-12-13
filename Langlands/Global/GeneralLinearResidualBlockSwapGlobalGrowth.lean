import Langlands.Global.GeneralLinearResidualJointGrowth
import Langlands.Global.GeneralLinearResidualBlockSwapGlobalNormalizedHolomorphy

/-! # Quotient growth in the global block-swap normalization -/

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

open private padicSmooth from Langlands.Global.Factors.CuspidalPairEisensteinPadicSemilocalIntertwining
variable {F : Type u} [Field F] [NumberField F] {r t : ℕ}

local notation "N" => (r + t + 2)
local notation "Nv" => (r + 1 + (t + 1))
local notation "Rect" v:max => Matrix (Fin (t + 1)) (Fin (r + 1)) (FiniteCompletion F v)
local notation "MatInf" => Matrix (Fin (t + 1)) (Fin (r + 1)) (InfiniteAdeles F)
local notation "hm" => Nat.succ_pos r
local notation "hn" => Nat.succ_pos t
set_option quotPrecheck false in
local notation "padicData" v:max => (CompletionPadic.padicField v).canonicalTopologicalData

private local instance (v : FinitePlace F) : MeasurableSpace (FiniteCompletion F v) := borel _
private local instance (v : FinitePlace F) : BorelSpace (FiniteCompletion F v) := ⟨rfl⟩
private local instance (v : FinitePlace F) : SecondCountableTopology (FiniteCompletion F v) :=
  finiteCompletion_secondCountableTopology F v
private local instance (v : FinitePlace F) : LocallyCompactSpace (FiniteCompletion F v) :=
  (isCompact_adicCompletionIntegers F v).locallyCompactSpace_of_mem_nhds_of_addGroup
    ((Valued.isOpen_valuationSubring _).mem_nhds (v.adicCompletionIntegers F).zero_mem)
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
open Langlands.ComplexAnalysis
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

/-- The compact evaluations of the sign-translated flat sections after
application of the archimedean operators, including their denominators. -/
def HasBlockSwapArchimedeanQuotientGrowth
    (P : ∀ i, MeromorphicFamily
      (B' := NormalizedIntertwining.permutedShape (blockShape r t) LocalJacquet.swapBlocks) (π i)
      (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i)) id
      (NormalizedIntertwining.permutedParameter (B := blockShape r t) LocalJacquet.swapBlocks)) : Prop :=
  ∀ (i : Index F) (x : inducedKFinite (π i) (placeParameter r t 0)) k m,
    HasRightQuotientGrowth (fun s => ((P i).den (placeParameter r t s))⁻¹ *
      compactRestriction (archimedeanBlockSwapNormalizedOperators P i s
        (flatTransport (compactPictureParameterIndependenceFor (placeField i)) (π i)
          (placeParameter r t 0) (placeParameter r t s) x)) k m)

omit [CompactSpace (AdeleQuotient F)] in
private theorem growth_twist (v : FinitePlace F) (y : FiniteLocalGL F Nv v) :
    HasRightQuotientGrowth (fun s : ℂ => (determinantTwist (r := r) (t := t) v s y : ℂ)) := by
  have he : determinantExponent r t = fun z => z * determinantExponent r t 1 := by
    funext z
    unfold determinantExponent
    ring
  simp only [determinantTwist_apply]
  rw [he]
  exact .of_strip (.cpow_linear _ _ (by simp))

omit [CompactSpace (AdeleQuotient F)] in
private theorem growth_height (x : AdelicGL F N) :
    HasRightQuotientGrowth (fun s : ℂ => heightPower F r t s x) := by
  simp only [heightPower, div_eq_mul_inv, mul_assoc]
  exact .of_strip (.exp_linear _)

private theorem growth_den (S : Finset (FinitePlace F)) (Q : ∀ v : S, FinFamily v.1) :
    HasStripExponentialGrowth (fun z => ∏ v, (Q v).denAt
      (Langlands.NormalizedIntertwining.balancedTwoBlockParameter z)) := by
  exact HasStripExponentialGrowth.finset_prod _ _ fun v _ =>
    Langlands.NormalizedIntertwining.hasStripExponentialGrowth_regularEval_balanced _ (Q v).den

private theorem diff_den (S : Finset (FinitePlace F)) (Q : ∀ v : S, FinFamily v.1) :
    Differentiable ℂ (fun z => ∏ v, (Q v).denAt
      (Langlands.NormalizedIntertwining.balancedTwoBlockParameter z)) := by
  refine Differentiable.fun_finsetProd fun v _ => ?_
  intro s
  exact ((Langlands.NormalizedIntertwining.analyticOnNhd_regularEval _ (Q v).den
    (Langlands.NormalizedIntertwining.balancedTwoBlockParameter s)
    (Set.mem_univ _)).differentiableAt).comp s (differentiable_balancedTwoBlockParameter s)

omit [CompactSpace (AdeleQuotient F)] in
set_option maxHeartbeats 150000 in
private theorem growth_rep (v : FinitePlace F)
    (P₀ : Rep.{u} ℂ (FiniteLocalGL F (r + 1) v)) (P₁ : Rep.{u} ℂ (FiniteLocalGL F (t + 1) v))
    (h₀ : @IsSmooth ℂ (FiniteLocalGL F (r + 1) v) P₀.V _ _ _ _
      ((padicData v).generalLinearTopology (r + 1)) P₀.ρ)
    (h₁ : @IsSmooth ℂ (FiniteLocalGL F (t + 1) v) P₁.V _ _ _ _
      ((padicData v).generalLinearTopology (t + 1)) P₁.ρ)
    (Q : letI := (padicData v).topology
      Langlands.NormalizedIntertwining.RationalFamily
        (Classification.twoBlockFactors hm hn (canonRep v (r + 1) P₀ h₀) (canonRep v (t + 1) P₁ h₁))
        (Langlands.NormalizedIntertwining.permutedBlocks (Equiv.swap (0 : Fin 2) 1)
          (Classification.twoBlockFactors hm hn (canonRep v (r + 1) P₀ h₀)
            (canonRep v (t + 1) P₁ h₁)))
        id (Langlands.NormalizedIntertwining.permutedParameter (Equiv.swap (0 : Fin 2) 1)))
    (f : ∀ z : ℂ, (padicData v).ShahidiSourceSpace hm hn z P₀.ρ P₁.ρ)
    (hf : Langlands.NormalizedIntertwining.IsFlatShahidiSourceFamily
      (F := CompletionPadic.padicField v) r t P₀.ρ P₁.ρ f)
    (y : FiniteLocalGL F Nv v) :
    IsQuotientCombination fun z => padicNormalizedValue v P₀ P₁ h₀ h₁ Q z y (f z) := by
  exact Langlands.NormalizedIntertwining.balancedNormalizedValue_quotientCombination.{u, u}
    (F := padicField v) (m := r) (n := t)
    (canonRep v (r + 1) P₀ h₀) (canonRep v (t + 1) P₁ h₁) Q f hf y

set_option maxHeartbeats 300000 in
private theorem growth_padic (v : FinitePlace F) (Q : FinFamily v)
    (y : FiniteLocalGL F Nv v)
    (f : (padicData v).ShahidiSourceSpace hm hn 0 (π₁ v) (π₂ v)) :
    IsQuotientCombination fun z => padicNormalizedValue v (D.localFactor v).obj
      (Dd.localFactor v).obj (padicSmooth v (D.localFactor v)) (padicSmooth v (Dd.localFactor v))
      Q z y (padicFlatShift D Dd v 0 z f) := by
  exact growth_rep v (D.localFactor v).obj (Dd.localFactor v).obj
    (padicSmooth v (D.localFactor v)) (padicSmooth v (Dd.localFactor v))
    Q (fun s => padicFlatShift D Dd v 0 s f)
    (isFlatShahidiSourceFamily_padicFlatShift D Dd v f) y

set_option maxHeartbeats 550000 in
private theorem growth_sum (S : Finset (FinitePlace F))
    (Q : ∀ v : S, FinFamily v.1)
    (P : ∀ i, MeromorphicFamily
      (B' := NormalizedIntertwining.permutedShape (blockShape r t) LocalJacquet.swapBlocks) (π i)
      (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i)) id
      (NormalizedIntertwining.permutedParameter (B := blockShape r t) LocalJacquet.swapBlocks))
    (hadm : ∀ i j, IsAdmissibleGKModule
      ((permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i)) j).gkRep)
    (hP : HasBlockSwapArchimedeanQuotientGrowth P)
    (g : AdelicGL F N) {d : ℕ}
    (Λ : Fin d → (⨂[ℂ] v : S, PairSpace D Dd v.1) →ₗ[ℂ] PairFinite T (dualRealization T'))
    (f_fin : Fin d → ∀ v : S, (padicData v.1).ShahidiSourceSpace hm hn 0 (π₁ v.1) (π₂ v.1))
    (f_inf : Fin d → ∀ i, inducedKFinite (π i) (placeParameter r t 0)) :
    HasRightQuotientGrowth fun s => (∏ i, ((P i).den (placeParameter r t s))⁻¹) *
      blockSwapFlatNormalizedSum e₀ e₁ D Dd S
      (finiteBlockSwapNormalizedValues D Dd S Q) (archimedeanBlockSwapNormalizedOperators P)
      s g Λ f_fin f_inf := by
  have hY : ∀ (j : Fin d) (v : S), IsQuotientCombination fun s =>
      finiteBlockSwapNormalizedValues D Dd S Q v s (padicBlockSwapPoint v.1 0 g)
        (padicFlatShift D Dd v.1 0 s (f_fin j v)) := by
    intro j v
    have h := growth_padic D Dd v.1 (Q v) (padicBlockSwapPoint v.1 0 g) (f_fin j v)
    exact h.map pairFlip.symm.toLinearMap
  have hZ : ∀ j : Fin d, HasQuotientCompactPictures
      (fun s (_ : Index F) => NormalizedIntertwining.permutedParameter (B := blockShape r t)
        LocalJacquet.swapBlocks (placeParameter r t s))
      (fun s i => ((P i).den (placeParameter r t s))⁻¹ • archimedeanBlockSwapNormalizedOperators P i s
        (flatTransport (compactPictureParameterIndependenceFor (placeField i)) (π i)
          (placeParameter r t 0) (placeParameter r t s) (f_inf j i))) := fun j =>
    (hasHolomorphicCompactPictures_archimedeanBlockSwapNormalizedOperators P hadm (f_inf j)).smul_quotient
      (fun i s => ((P i).den (placeParameter r t s))⁻¹) (fun i => hP i (f_inf j i))
  let s' (s : ℂ) (_ : Index F) := NormalizedIntertwining.permutedParameter (B := blockShape r t)
    LocalJacquet.swapBlocks (placeParameter r t s)
  have hs : ∀ i j z, s' z i j = z * s' 1 i j := by
    intro i j z
    unfold s' NormalizedIntertwining.permutedParameter
    rw [placeParameter_apply_eq_mul z, mul_comm]
  have h := quotient_sum_jointTransport_of_isQuotientCombination
    (jointPermuted (B := blockShape r t) LocalJacquet.swapBlocks (cuspidalJointRealization e₀ e₁))
    (fun s (_ : Index F) => NormalizedIntertwining.permutedParameter (B := blockShape r t)
      LocalJacquet.swapBlocks (placeParameter r t s)) hs Λ
    (fun j v s => finiteBlockSwapNormalizedValues D Dd S Q v s (padicBlockSwapPoint v.1 0 g)
      (padicFlatShift D Dd v.1 0 s (f_fin j v))) hY
    (fun j s i => ((P i).den (placeParameter r t s))⁻¹ • archimedeanBlockSwapNormalizedOperators P i s
      (flatTransport (compactPictureParameterIndependenceFor (placeField i)) (π i)
        (placeParameter r t 0) (placeParameter r t s) (f_inf j i))) hZ
    (fun i => (placeModel i).component g)
  refine h.congr (Filter.Eventually.of_forall fun s => ?_)
  have he := blockSwapNormalizedJointSum_smul e₀ e₁ D Dd S s g Λ
    (fun j v => finiteBlockSwapNormalizedValues D Dd S Q v s (padicBlockSwapPoint v.1 0 g)
      (padicFlatShift D Dd v.1 0 s (f_fin j v)))
    (fun j i => archimedeanBlockSwapNormalizedOperators P i s
      (flatTransport (compactPictureParameterIndependenceFor (placeField i)) (π i)
        (placeParameter r t 0) (placeParameter r t s) (f_inf j i)))
    (fun _ => 1) (fun i => ((P i).den (placeParameter r t s))⁻¹)
  simp only [one_smul, Finset.prod_const_one, one_mul] at he
  exact he

theorem hasRightQuotientGrowth_blockSwapGlobalNormalizedValue (S : Finset (FinitePlace F))
    (μS : ∀ v : S, Measure (Rect v.1)) [∀ v, (μS v).IsAddHaarMeasure]
    (μ : ∀ i : Index F, AdditiveHaarMeasure (placeField i))
    (Q : ∀ v : S, FinFamily v.1)
    (P : ∀ i, MeromorphicFamily
      (B' := NormalizedIntertwining.permutedShape (blockShape r t) LocalJacquet.swapBlocks) (π i)
      (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i)) id
      (NormalizedIntertwining.permutedParameter (B := blockShape r t) LocalJacquet.swapBlocks))
    (hadm : ∀ i j, IsAdmissibleGKModule
      ((permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i)) j).gkRep)
    (hP : HasBlockSwapArchimedeanQuotientGrowth P)
    (cf : S → ℂ) (κ : Index F → ℝ≥0) (g : AdelicGL F N) {d : ℕ}
    (Λ : Fin d → (⨂[ℂ] v : S, PairSpace D Dd v.1) →ₗ[ℂ] PairFinite T (dualRealization T'))
    (f_fin : Fin d → ∀ v : S, (padicData v.1).ShahidiSourceSpace hm hn 0 (π₁ v.1) (π₂ v.1))
    (f_inf : Fin d → ∀ i, inducedKFinite (π i) (placeParameter r t 0)) :
    HasRightQuotientGrowth (fun s => blockSwapGlobalNormalizedValue e₀ e₁ D Dd S μS μ Q P cf κ
      s g Λ f_fin f_inf) := by
  have h := (growth_sum e₀ e₁ D Dd S Q P hadm hP g Λ f_fin f_inf).div_entire
    (diff_den D Dd S Q) (growth_den D Dd S Q)
  simp only [blockSwapGlobalNormalizedValue, div_eq_mul_inv, mul_inv,
    mul_assoc]
  refine (HasRightQuotientGrowth.const _).fun_mul ((HasRightQuotientGrowth.prod _
    (fun v _ => growth_twist v.1 _)).fun_mul ((HasRightQuotientGrowth.const _).fun_mul
    ((growth_height _).fun_mul ((HasRightQuotientGrowth.const _).fun_mul
      ((HasRightQuotientGrowth.const _).fun_mul ?_)))))
  refine h.congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [Pi.div_apply, div_eq_mul_inv, Finset.prod_inv_distrib]
  ring

end Langlands.Global.CuspidalPairEisenstein
