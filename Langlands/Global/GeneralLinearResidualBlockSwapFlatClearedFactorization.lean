import Langlands.Global.GeneralLinearResidualBlockSwapClearedFactorization
import Langlands.Global.Factors.CuspidalPairEisensteinJointFlat

/-! # The s-uniform cleared factorization of the archimedean block-swap integral

`JointBlockSwapFlatFactorizationStatement` writes, for `Re s` large, the archimedean block-swap
integral of `φ` at `g` as a sum of joint transports of the values of Shahidi's operators and of the
archimedean intertwining integrals on flat data chosen independently of `s`. This file combines it
with families of cleared local identities, `den v s • (Shahidi value) = num v s • Y v s` at the
places of `S` and `denInf i s • (open-cell intertwining) = numInf i s • Z i s` at the infinite
places, valid for `Re s > a₀`. The result `blockSwapArchimedeanIntegral_flat_cleared` writes
`(∏ den) (∏ denInf)` times the integral as the explicit scalars times `(∏ num) (∏ numInf)` times
`blockSwapFlatNormalizedSum`, the normalized joint sum of the vectors `Y v s` and `Z i s` of the
same flat data. This is the shape of the normalization of the global intertwining operator in
Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989), §III.1, with the
local normalizations supplied as hypotheses. -/

noncomputable section

universe u w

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


/-- The **flat normalized sum**: given families `Y v s` of finite-place normalized values and
`Z i s` of archimedean normalized operators, flat finite data `f_fin`, flat archimedean data
`f_inf` and functionals `Λ`, the normalized joint sum `blockSwapNormalizedJointSum` of the vectors
`Y v s (padicBlockSwapPoint v 0 g) (padicFlatShift D Dd v 0 s (f_fin j v))` and of the vectors
`Z i s` of the flat transports of `f_inf j i` from the parameter `0` to the parameter `s`. -/
def blockSwapFlatNormalizedSum (S : Finset (FinitePlace F))
    (Y : ∀ v : S, ∀ s : ℂ, FiniteLocalGL F Nv v.1 →
      (padicData v.1).ShahidiSourceSpace hm hn s (π₁ v.1) (π₂ v.1) → PairSpace D Dd v.1)
    (Z : ∀ i, ∀ s : ℂ, inducedKFinite (π i) (placeParameter r t s) →
      inducedKFinite (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i))
        (NormalizedIntertwining.permutedParameter (B := blockShape r t) LocalJacquet.swapBlocks
          (placeParameter r t s)))
    (s : ℂ) (g : AdelicGL F N) {d : ℕ}
    (Λ : Fin d → (⨂[ℂ] v : S, PairSpace D Dd v.1) →ₗ[ℂ] PairFinite T (dualRealization T'))
    (f_fin : Fin d → ∀ v : S, (padicData v.1).ShahidiSourceSpace hm hn 0 (π₁ v.1) (π₂ v.1))
    (f_inf : Fin d → ∀ i, inducedKFinite (π i) (placeParameter r t 0)) : ℂ :=
  blockSwapNormalizedJointSum e₀ e₁ D Dd S s g Λ
    (fun j v => Y v s (padicBlockSwapPoint v.1 0 g) (padicFlatShift D Dd v.1 0 s (f_fin j v)))
    (fun j i => Z i s (flatTransport (compactPictureParameterIndependenceFor (placeField i))
      (π i) (placeParameter r t 0) (placeParameter r t s) (f_inf j i)))

/-- Moving a scalar factor `p` past three factors. -/
theorem BlockSwapCleared.mul_mul_mul_mul_of_mul_eq {p c k h x y : ℂ} (hxy : p * x = y) :
    p * (c * (k * (h * x))) = c * (k * (h * y)) := by
  rw [mul_left_comm, mul_left_comm p, mul_left_comm p, hxy]

set_option backward.isDefEq.respectTransparency true in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- **The cleared factorization, uniform in `s`.** Suppose the factorization of
`JointBlockSwapFlatFactorizationStatement` holds, and that for `Re s > a₀` the local operators
are cleared: at each place `v` of `S`, `den v s` times the value of Shahidi's operator on every
section `f` of the convergence domain at every `y` is `num v s` times `Y v s y f`, and at each
infinite place `i`, `denInf i s` times the open-cell form of every intertwining integral `A` for
`μ i` is `numInf i s` times `Z i s`. Then for some `a` and every `g` there are flat data, as in
the statement, such that for `Re s > a`, `(∏ den) (∏ denInf)` times
`blockSwapArchimedeanIntegral r t S φ s g` is `jointCellFactor r t μ` times the determinant
characters and measure ratios, times `heightPower`, times `(∏ num) (∏ numInf)` times
`blockSwapFlatNormalizedSum` of `Y`, `Z` and the flat data. -/
theorem blockSwapArchimedeanIntegral_flat_cleared (S : Finset (FinitePlace F))
    {φ : AdelicGL F N → ℂ} (μS : ∀ v : S, Measure (Rect v.1)) [∀ v, (μS v).IsAddHaarMeasure]
    (μ : ∀ i : Index F, AdditiveHaarMeasure (placeField i))
    (hJ : JointBlockSwapFlatFactorizationStatement r t e₀ e₁ D Dd S φ μS μ) (a₀ : ℝ)
    (den num : S → ℂ → ℂ)
    (Y : ∀ v : S, ∀ s : ℂ, FiniteLocalGL F Nv v.1 →
      (padicData v.1).ShahidiSourceSpace hm hn s (π₁ v.1) (π₂ v.1) → PairSpace D Dd v.1)
    (hY : ∀ v : S, ∀ s : ℂ, a₀ < s.re →
      ∀ (f : (padicData v.1).shahidiSourceDomain hm hn s (π₁ v.1) (π₂ v.1) (μS v))
        (y : FiniteLocalGL F Nv v.1),
        den v s • pairFlip.symm ((padicData v.1).shahidiTargetEval hm hn s (π₁ v.1) (π₂ v.1)
          ((padicData v.1).shahidiIntertwining hm hn s (π₁ v.1) (π₂ v.1)
            (modulusScaling v.1 (μS v)) (padicSmooth v.1 (D.localFactor v.1))
            (padicSmooth v.1 (Dd.localFactor v.1)) f) y) = num v s • Y v s y f.val)
    (denInf numInf : Index F → ℂ → ℂ)
    (Z : ∀ i, ∀ s : ℂ, inducedKFinite (π i) (placeParameter r t s) →
      inducedKFinite (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i))
        (NormalizedIntertwining.permutedParameter (B := blockShape r t) LocalJacquet.swapBlocks
          (placeParameter r t s)))
    (hZ : ∀ i, ∀ s : ℂ, a₀ < s.re →
      ∀ A : InducedMap (B := blockShape r t)
          (B' := NormalizedIntertwining.permutedShape (blockShape r t) LocalJacquet.swapBlocks)
          (π i) (placeParameter r t s)
          (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i))
          (NormalizedIntertwining.permutedParameter (B := blockShape r t) LocalJacquet.swapBlocks
            (placeParameter r t s)),
        IsIntertwiningIntegral (F := placeField i) (B := blockShape r t) (μ i)
          LocalJacquet.swapBlocks (π i) (placeParameter r t s) A →
        ∀ f, denInf i s • openCellIntertwining A f = numInf i s • Z i s f) :
    ∃ a : ℝ, ∀ g : AdelicGL F N,
      ∃ (d : ℕ) (f_fin : Fin d → ∀ v : S,
          (padicData v.1).ShahidiSourceSpace hm hn 0 (π₁ v.1) (π₂ v.1))
        (Λ : Fin d → (⨂[ℂ] v : S, PairSpace D Dd v.1) →ₗ[ℂ] PairFinite T (dualRealization T'))
        (f_inf : Fin d → ∀ i, inducedKFinite (π i) (placeParameter r t 0)),
        ∀ s : ℂ,
          (∀ (y : ∀ v : S, FiniteLocalGL F Nv v.1)
            (g' : ∀ i : Index F, Langlands.GeneralLinear N (placeField i)),
            twisted (r := r) (t := t) φ s
                (blockSemilocal r t S y * jointInclusion N g' * blockSwapFiniteBase r t S g) =
              (∏ v : S, (determinantTwist (r := r) (t := t) v.1 s (y v) : ℂ)) *
                (heightPower F r t s (blockSwapFiniteBase r t S g) *
                  ∑ j, jointTransport (fun _ => placeParameter r t s)
                    (cuspidalJointRealization e₀ e₁)
                    (Λ j (PiTensorProduct.tprod ℂ fun v =>
                      (padicData v.1).shahidiSourceEval hm hn s (π₁ v.1) (π₂ v.1)
                        (padicFlatShift D Dd v.1 0 s (f_fin j v)) (y v)) ⊗ₜ
                      PiTensorProduct.tprod ℂ fun i =>
                        flatTransport (compactPictureParameterIndependenceFor (placeField i))
                          (π i) (placeParameter r t 0) (placeParameter r t s) (f_inf j i)) g')) ∧
          (a < s.re →
            ∃ _hmem : ∀ j v, padicFlatShift D Dd v.1 0 s (f_fin j v) ∈
                (padicData v.1).shahidiSourceDomain hm hn s (π₁ v.1) (π₂ v.1) (μS v),
              Integrable (fun p : MatInf × (∀ v : S, Rect v.1) =>
                  blockSwapTwistedKernel φ s g
                    (archimedeanMatrix F r t p.1 + localMatricesHom r t S p.2))
                ((archimedeanOpenCellHaar F r t).prod
                  (Measure.pi fun v : S => localBlockSwapMeasure r t v.1)) →
              ∀ A : ∀ i, InducedMap (B := blockShape r t)
                  (B' := NormalizedIntertwining.permutedShape (blockShape r t)
                    LocalJacquet.swapBlocks) (π i)
                  (placeParameter r t s)
                  (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i))
                  (NormalizedIntertwining.permutedParameter (B := blockShape r t)
                    LocalJacquet.swapBlocks (placeParameter r t s)),
                (∀ i, IsIntertwiningIntegral (F := placeField i) (B := blockShape r t) (μ i)
                  LocalJacquet.swapBlocks (π i) (placeParameter r t s) (A i)) →
                ((∏ v, den v s) * ∏ i, denInf i s) * blockSwapArchimedeanIntegral r t S φ s g =
                  ((jointCellFactor r t μ : ℝ) : ℂ) *
                    ((∏ v : S, (determinantTwist (r := r) (t := t) v.1 s
                          (padicBlockSwapPoint v.1 0 g) : ℂ) *
                        ((padicBlockSwapMeasureRatio v.1 (μS v) : ℝ) : ℂ)) *
                      (heightPower F r t s (blockSwapFiniteBase r t S g) *
                        (((∏ v, num v s) * ∏ i, numInf i s) *
                          blockSwapFlatNormalizedSum e₀ e₁ D Dd S Y Z s g Λ f_fin
                            f_inf)))) := by
  obtain ⟨a, ha⟩ := hJ
  refine ⟨max a a₀, fun g => ?_⟩
  have hg := ha g
  obtain ⟨d, f_fin, Λ, f_inf, hfl⟩ := hg
  refine ⟨d, f_fin, Λ, f_inf, fun s => ⟨(hfl s).1, fun hs => ?_⟩⟩
  have hs₁ : a < s.re := lt_of_le_of_lt (le_max_left _ _) hs
  have hs₀ : a₀ < s.re := lt_of_le_of_lt (le_max_right _ _) hs
  have hcl := (hfl s).2 hs₁
  obtain ⟨hmem, hint⟩ := hcl
  refine ⟨hmem, fun hInt A hA => ?_⟩
  have heq := hint hInt A hA
  refine (congrArg (_ * ·) heq).trans (BlockSwapCleared.mul_mul_mul_mul_of_mul_eq ?_)
  exact BlockSwapCleared.prod_mul_sum_tmul_tprod _ _ Λ _ _ _ _ (fun v => den v s)
    (fun v => num v s) (fun i => denInf i s) (fun i => numInf i s)
    (fun j v => hY v s hs₀ ⟨padicFlatShift D Dd v.1 0 s (f_fin j v), hmem j v⟩
      (padicBlockSwapPoint v.1 0 g))
    (fun j i => hZ i s hs₀ (A i) (hA i) _)

end Langlands.Global.CuspidalPairEisenstein
