import Langlands.Global.GeneralLinearResidualBlockSwapGlobalNormalization
import Langlands.Global.GeneralLinearResidualBlockSwapNormalizedHolomorphy
import Langlands.Representation.NormalizedIntertwining.RegularEvalAnalytic

/-! # Meromorphy of the global normalized block-swap value

The global normalized value `blockSwapGlobalNormalizedValue` is a quotient of two entire functions
of `s`: the numerator is built from the determinant characters, the height power and the flat
normalized sum (entire by `differentiable_blockSwapFlatNormalizedSum`), and the denominator is the
product of the denominators of the normalized presentations along the parameter lines. Hence it
is meromorphic in `s`, and holomorphic at every point where all these presentations are regular.
See the paired Markdown. -/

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

/-! ### Entire factors -/

omit [CompactSpace (AdeleQuotient F)] in
/-- The determinant character `|det y|_v ^ (s (t - r) / (2N))` at a fixed `y` is an entire function
of `s`. -/
theorem differentiable_determinantTwist (v : FinitePlace F) (y : FiniteLocalGL F Nv v) :
    Differentiable ℂ (fun s : ℂ => (determinantTwist (r := r) (t := t) v s y : ℂ)) := by
  have he : Differentiable ℂ (determinantExponent r t) := by
    unfold determinantExponent
    fun_prop
  simp only [determinantTwist_apply]
  exact fun s => (he s).const_cpow (Or.inl (by simp))

omit [CompactSpace (AdeleQuotient F)] in
/-- The height power at a fixed point is an entire function of `s`. -/
theorem differentiable_heightPower (x : AdelicGL F N) :
    Differentiable ℂ (fun s : ℂ => heightPower F r t s x) := by
  unfold heightPower
  fun_prop

/-- The balanced two-block parameter is a differentiable function of `s`. -/
theorem differentiable_balancedTwoBlockParameter :
    Differentiable ℂ Langlands.NormalizedIntertwining.balancedTwoBlockParameter := by
  have hb : Langlands.NormalizedIntertwining.balancedTwoBlockParameter = fun z =>
      Langlands.NormalizedIntertwining.balancedTwoBlockParameterCLM (fun _ => z) := by
    funext z
    rw [Langlands.NormalizedIntertwining.balancedTwoBlockParameterCLM_apply]
  rw [hb]
  exact Langlands.NormalizedIntertwining.balancedTwoBlockParameterCLM.differentiable.comp
    (differentiable_pi.mpr fun _ => differentiable_id)

/-! ### The normalizing denominator -/

/-- The normalizing denominator of the global normalized value: the product of the denominators of
the finite normalized presentations `Q v` at the balanced parameter of `s` and of the archimedean
normalized presentations `P i` at `placeParameter r t s`. It is the denominator by which
`blockSwapGlobalNormalizedValue` divides. -/
def blockSwapGlobalNormalizingDenominator (S : Finset (FinitePlace F))
    (Q : ∀ v : S, FinFamily v.1)
    (P : ∀ i, MeromorphicFamily
      (B' := NormalizedIntertwining.permutedShape (blockShape r t) LocalJacquet.swapBlocks) (π i)
      (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i)) id
      (NormalizedIntertwining.permutedParameter (B := blockShape r t) LocalJacquet.swapBlocks)) (s : ℂ) : ℂ :=
  (∏ v, (Q v).denAt (Langlands.NormalizedIntertwining.balancedTwoBlockParameter s)) *
    ∏ i, (P i).den (placeParameter r t s)

/-- The normalizing denominator is an entire function of `s`. -/
theorem differentiable_blockSwapGlobalNormalizingDenominator (S : Finset (FinitePlace F))
    (Q : ∀ v : S, FinFamily v.1)
    (P : ∀ i, MeromorphicFamily
      (B' := NormalizedIntertwining.permutedShape (blockShape r t) LocalJacquet.swapBlocks) (π i)
      (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i)) id
      (NormalizedIntertwining.permutedParameter (B := blockShape r t) LocalJacquet.swapBlocks)) :
    Differentiable ℂ (blockSwapGlobalNormalizingDenominator D Dd S Q P) := by
  unfold blockSwapGlobalNormalizingDenominator
  refine (Differentiable.fun_finsetProd fun v _ => ?_).mul
    (Differentiable.fun_finsetProd fun i _ =>
      (P i).den_differentiable.comp differentiable_placeParameter)
  intro s
  exact ((Langlands.NormalizedIntertwining.analyticOnNhd_regularEval _ (Q v).den
    (Langlands.NormalizedIntertwining.balancedTwoBlockParameter s)
    (Set.mem_univ _)).differentiableAt).comp s (differentiable_balancedTwoBlockParameter s)

/-- The normalizing denominator does not vanish at a point `z` at which all `Q v` are regular at
the balanced parameter of `z` and all `P i` are regular at `placeParameter r t z`. -/
theorem blockSwapGlobalNormalizingDenominator_ne_zero (S : Finset (FinitePlace F))
    (Q : ∀ v : S, FinFamily v.1)
    (P : ∀ i, MeromorphicFamily
      (B' := NormalizedIntertwining.permutedShape (blockShape r t) LocalJacquet.swapBlocks) (π i)
      (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i)) id
      (NormalizedIntertwining.permutedParameter (B := blockShape r t) LocalJacquet.swapBlocks)) {z : ℂ}
    (hQz : ∀ v : S, (Q v).IsRegularAt
      (Langlands.NormalizedIntertwining.balancedTwoBlockParameter z))
    (hPz : ∀ i, (P i).IsRegularAt (placeParameter r t z)) :
    blockSwapGlobalNormalizingDenominator D Dd S Q P z ≠ 0 :=
  mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun v _ => hQz v)
    (Finset.prod_ne_zero_iff.mpr fun i _ => hPz i)

/-! ### Meromorphy -/

set_option maxHeartbeats 2000000 in
/-- **Meromorphy of the global normalized value.** Under the hypotheses of
`differentiable_blockSwapFlatNormalizedSum`, the global normalized value is a meromorphic function
of `s`, holomorphic at every point `z` at which all `Q v` are regular at the balanced parameter of
`z` and all `P i` at `placeParameter r t z`. -/
theorem meromorphic_blockSwapGlobalNormalizedValue (S : Finset (FinitePlace F))
    (hI₀ : ∀ v : S, (D.localComponent v.1).IsIrreducible)
    (hA₀ : ∀ v : S, (D.localComponent v.1).IsAdmissible)
    (hI₁ : ∀ v : S, (Dd.localComponent v.1).IsIrreducible)
    (hA₁ : ∀ v : S, (Dd.localComponent v.1).IsAdmissible)
    (ψv : ∀ v : S, letI := (padicData v.1).topology
      UnitaryAdditiveCharacter (padicField v.1).Carrier)
    (ν : ∀ v : S, LocalFactor.PadicAbelian.SelfDualHaar (padicData v.1) (ψv v))
    (L : S → Fin 2 → Fin 2 → Polynomial ℂ) (ε : S → Fin 2 → Fin 2 → ℂˣ × ℤ)
    (Q₀ Q : ∀ v : S, FinFamily v.1)
    (hQ : IsFiniteBlockSwapNormalizedPresentation D Dd S ψv ν L ε Q₀ Q)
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
        f_fin f_inf) ∧
      ∀ z : ℂ, (∀ v : S, (Q v).IsRegularAt
          (Langlands.NormalizedIntertwining.balancedTwoBlockParameter z)) →
        (∀ i, (P i).IsRegularAt (placeParameter r t z)) →
        AnalyticAt ℂ (fun s => blockSwapGlobalNormalizedValue e₀ e₁ D Dd S μS μ Q P cf κ s g Λ
          f_fin f_inf) z := by
  have hSum := differentiable_blockSwapFlatNormalizedSum e₀ e₁ D Dd S hI₀ hA₀ hI₁ hA₁ ψv ν L ε
    Q₀ Q hQ P hadm g Λ f_fin f_inf
  have hnum : Differentiable ℂ (fun s : ℂ =>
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
                (archimedeanBlockSwapNormalizedOperators P) s g Λ f_fin f_inf)))) := by
    refine (differentiable_const _).mul (((Differentiable.fun_finsetProd fun v _ =>
      differentiable_determinantTwist v.1 _).mul (differentiable_const _)).mul
      ((differentiable_heightPower _).mul ((differentiable_const _).mul hSum)))
  have hden := differentiable_blockSwapGlobalNormalizingDenominator D Dd S Q P
  refine ⟨fun z => ((hnum.analyticAt z).meromorphicAt).div ((hden.analyticAt z).meromorphicAt),
    fun z hQz hPz => (hnum.analyticAt z).div (hden.analyticAt z)
      (blockSwapGlobalNormalizingDenominator_ne_zero D Dd S Q P hQz hPz)⟩

end Langlands.Global.CuspidalPairEisenstein
