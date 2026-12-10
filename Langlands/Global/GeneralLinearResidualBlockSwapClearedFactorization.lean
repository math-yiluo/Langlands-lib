import Langlands.Global.Factors.CuspidalPairEisensteinJointFactorization

/-! # The archimedean block-swap integral after clearing local normalizations -/

noncomputable section

universe u w

open scoped TensorProduct Classical ENNReal NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! ### Clearing scalars in a sum of tensors -/

namespace Langlands.Global.BlockSwapCleared

/-- Clearing scalars factor by factor in a sum of linear images of tensors: if
`a i • x j i = b i • y j i` and `a' k • x' j k = b' k • y' j k` for all `j, i, k`, then
`(∏ a) (∏ a')` times the sum over `j` of the values at `g` of `T (Λ j (⊗ x j) ⊗ (⊗ x' j))` is
`(∏ b) (∏ b')` times the same sum for `y, y'`. -/
theorem prod_mul_sum_tmul_tprod {ι κ G : Type*} [Fintype ι] [Fintype κ]
    {M : ι → Type*} {M' : κ → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    [∀ k, AddCommGroup (M' k)] [∀ k, Module ℂ (M' k)] {P : Type*} [AddCommGroup P] [Module ℂ P]
    {d : ℕ} (T : (P ⊗[ℂ] (⨂[ℂ] k, M' k)) →ₗ[ℂ] (G → ℂ)) (g : G)
    (Λ : Fin d → (⨂[ℂ] i, M i) →ₗ[ℂ] P) (x y : Fin d → ∀ i, M i) (x' y' : Fin d → ∀ k, M' k)
    (a b : ι → ℂ) (a' b' : κ → ℂ) (h : ∀ j i, a i • x j i = b i • y j i)
    (h' : ∀ j k, a' k • x' j k = b' k • y' j k) :
    ((∏ i, a i) * ∏ k, a' k) *
        ∑ j, T (Λ j (PiTensorProduct.tprod ℂ (x j)) ⊗ₜ PiTensorProduct.tprod ℂ (x' j)) g =
      ((∏ i, b i) * ∏ k, b' k) *
        ∑ j, T (Λ j (PiTensorProduct.tprod ℂ (y j)) ⊗ₜ PiTensorProduct.tprod ℂ (y' j)) g := by
  have hsmul : ∀ (c c' : ℂ) (X : ⨂[ℂ] i, M i) (X' : ⨂[ℂ] k, M' k) (j : Fin d),
      (c * c') * T (Λ j X ⊗ₜ X') g = T (Λ j (c • X) ⊗ₜ (c' • X')) g := by
    intro c c' X X' j
    rw [map_smul, TensorProduct.smul_tmul_smul, map_smul]
    rfl
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hsmul, hsmul, ← MultilinearMap.map_smul_univ, ← MultilinearMap.map_smul_univ,
    ← MultilinearMap.map_smul_univ, ← MultilinearMap.map_smul_univ]
  simp only [h j, h' j]

/-- Moving a scalar factor `p` past two factors `c` and `k`. -/
theorem mul_mul_mul_of_mul_eq {p c k x y : ℂ} (h : p * x = y) :
    p * (c * (k * x)) = c * (k * y) := by
  rw [mul_left_comm, mul_left_comm p, h]

end Langlands.Global.BlockSwapCleared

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
  (D : CuspidalSpectralPresentation.{u, w} T)
  (Dd : CuspidalSpectralPresentation.{u, w} (dualRealization T'))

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

/-- The **normalized joint sum**: for vectors `Y j v` in the finite pair spaces and `K`-finite
vectors `Z j i` of the swapped induced representations at the infinite places, the sum over `j`
of the joint transports, for the permuted joint realization, of `Λ j (⊗_v Y j v) ⊗ (⊗_i Z j i)`
at the archimedean components of `g`. -/
def blockSwapNormalizedJointSum (S : Finset (FinitePlace F)) (s : ℂ) (g : AdelicGL F N) {d : ℕ}
    (Λ : Fin d → (⨂[ℂ] v : S, PairSpace D Dd v.1) →ₗ[ℂ] PairFinite T (dualRealization T'))
    (Y : Fin d → ∀ v : S, PairSpace D Dd v.1)
    (Z : Fin d → ∀ i, inducedKFinite (permutedBlocks (B := blockShape r t)
      LocalJacquet.swapBlocks (π i)) (NormalizedIntertwining.permutedParameter
        (B := blockShape r t) LocalJacquet.swapBlocks (placeParameter r t s))) : ℂ :=
  ∑ j, jointTransport
    (B := NormalizedIntertwining.permutedShape (blockShape r t) LocalJacquet.swapBlocks)
    (fun _ => NormalizedIntertwining.permutedParameter (B := blockShape r t)
      LocalJacquet.swapBlocks (placeParameter r t s))
    (jointPermuted (B := blockShape r t) LocalJacquet.swapBlocks (cuspidalJointRealization e₀ e₁))
    (Λ j (PiTensorProduct.tprod ℂ (Y j)) ⊗ₜ PiTensorProduct.tprod ℂ (Z j))
    (fun i => (placeModel i).component g)

set_option backward.isDefEq.respectTransparency true in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- **The cleared factorization of the archimedean block-swap integral.** Under the hypotheses of
`blockSwapArchimedeanIntegral_eq_sum`, suppose that at each place `v` of `S` the value at
`y_v = padicBlockSwapPoint v 0 g` of Shahidi's operator applied to `f' j v`, multiplied by
`den v`, is `num v • Y j v`, and that at each infinite place `i` the open-cell form of `A i`
applied to `f_inf j i`, multiplied by `denInf i`, is `numInf i • Z j i`. Then
`(∏ den) (∏ denInf)` times `blockSwapArchimedeanIntegral r t S φ s g` is `jointCellFactor r t μ`
times the product over `S` of the determinant characters and measure ratios, times
`(∏ num) (∏ numInf)`, times the normalized joint sum `blockSwapNormalizedJointSum` of `Λ`, `Y`
and `Z`. -/
theorem blockSwapArchimedeanIntegral_cleared (S : Finset (FinitePlace F)) {φ : AdelicGL F N → ℂ}
    (he₀ : ∀ i, IsBlockModel T.placeDensityModels i (π i (0 : Fin 2)) (e₀ i))
    (he₁ : ∀ i, IsBlockModel (dualRealization T').placeDensityModels i (π i (1 : Fin 2)) (e₁ i))
    (hirr : ∀ i k, (π i k).IsIrreducibleAdmissible)
    (s : ℂ) (g : AdelicGL F N) (μS : ∀ v : S, Measure (Rect v.1)) [∀ v, (μS v).IsAddHaarMeasure]
    (μ : ∀ i : Index F, AdditiveHaarMeasure (placeField i)) {d : ℕ}
    (f' : Fin d → ∀ v : S, (padicData v.1).shahidiSourceDomain hm hn s (π₁ v.1) (π₂ v.1) (μS v))
    (Λ : Fin d → (⨂[ℂ] v : S, PairSpace D Dd v.1) →ₗ[ℂ] PairFinite T (dualRealization T'))
    (f_inf : Fin d → ∀ i, inducedKFinite (π i) (placeParameter r t s))
    (hloc : ∀ (y : ∀ v : S, FiniteLocalGL F Nv v.1)
      (g' : ∀ i : Index F, Langlands.GeneralLinear N (placeField i)),
      twisted (r := r) (t := t) φ s
          (blockSemilocal r t S y * jointInclusion N g' * blockSwapFiniteBase r t S g) =
        (∏ v : S, (determinantTwist (r := r) (t := t) v.1 s (y v) : ℂ)) *
          ∑ j, jointTransport (fun _ => placeParameter r t s) (cuspidalJointRealization e₀ e₁)
            (Λ j (PiTensorProduct.tprod ℂ fun v =>
              (padicData v.1).shahidiSourceEval hm hn s (π₁ v.1) (π₂ v.1) (f' j v).val
                (y v)) ⊗ₜ
              PiTensorProduct.tprod ℂ (f_inf j)) g')
    (hInt : Integrable (fun p : MatInf × (∀ v : S, Rect v.1) =>
        blockSwapTwistedKernel φ s g (archimedeanMatrix F r t p.1 + localMatricesHom r t S p.2))
      ((archimedeanOpenCellHaar F r t).prod
        (Measure.pi fun v : S => localBlockSwapMeasure r t v.1)))
    (hslot : IsSlotIntegrable μ LocalJacquet.swapBlocks (fun _ => placeParameter r t s)
      (cuspidalJointRealization e₀ e₁))
    (A : ∀ i, InducedMap (B := blockShape r t)
      (B' := NormalizedIntertwining.permutedShape (blockShape r t) LocalJacquet.swapBlocks) (π i)
      (placeParameter r t s)
      (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i))
      (NormalizedIntertwining.permutedParameter (B := blockShape r t) LocalJacquet.swapBlocks
        (placeParameter r t s)))
    (hA : ∀ i, IsIntertwiningIntegral (F := placeField i) (B := blockShape r t) (μ i)
      LocalJacquet.swapBlocks (π i) (placeParameter r t s) (A i))
    (den num : S → ℂ) (Y : Fin d → ∀ v : S, PairSpace D Dd v.1)
    (hY : ∀ j v, den v • pairFlip.symm
        ((padicData v.1).shahidiTargetEval hm hn s (π₁ v.1) (π₂ v.1)
          ((padicData v.1).shahidiIntertwining hm hn s (π₁ v.1) (π₂ v.1)
            (modulusScaling v.1 (μS v)) (padicSmooth v.1 (D.localFactor v.1))
            (padicSmooth v.1 (Dd.localFactor v.1)) (f' j v))
          (padicBlockSwapPoint v.1 0 g)) = num v • Y j v)
    (denInf numInf : Index F → ℂ)
    (Z : Fin d → ∀ i, inducedKFinite (permutedBlocks (B := blockShape r t)
      LocalJacquet.swapBlocks (π i)) (NormalizedIntertwining.permutedParameter
        (B := blockShape r t) LocalJacquet.swapBlocks (placeParameter r t s)))
    (hZ : ∀ j i, denInf i • openCellIntertwining (A i) (f_inf j i) = numInf i • Z j i) :
    ((∏ v, den v) * ∏ i, denInf i) * blockSwapArchimedeanIntegral r t S φ s g =
      ((jointCellFactor r t μ : ℝ) : ℂ) *
        ((∏ v : S, (determinantTwist (r := r) (t := t) v.1 s (padicBlockSwapPoint v.1 0 g) : ℂ) *
            ((padicBlockSwapMeasureRatio v.1 (μS v) : ℝ) : ℂ)) *
          (((∏ v, num v) * ∏ i, numInf i) *
            blockSwapNormalizedJointSum e₀ e₁ D Dd S s g Λ Y Z)) := by
  have heq := blockSwapArchimedeanIntegral_eq_sum (r := r) (t := t) (φ := φ) e₀ e₁ D Dd S
    he₀ he₁ hirr s g μS μ f' Λ f_inf hloc hInt hslot A hA
  refine (congrArg (_ * ·) heq).trans (BlockSwapCleared.mul_mul_mul_of_mul_eq ?_)
  exact BlockSwapCleared.prod_mul_sum_tmul_tprod _ _ Λ _ Y _ Z den num denInf numInf hY hZ

end Langlands.Global.CuspidalPairEisenstein
