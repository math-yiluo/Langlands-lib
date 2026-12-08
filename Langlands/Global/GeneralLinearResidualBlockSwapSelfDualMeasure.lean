import Langlands.Global.RankinSelberg.SelfDualAdelicVolume
import Langlands.Global.GeneralLinearResidualBlockSwapArchimedeanReduction
import Langlands.Global.RankinSelberg.RectangleTateProof

/-! # Self-dual measures for the exceptional part of a block-swap integral

The covolume-one measure of the ordinary block-swap integral transports to the product
self-dual measure on the archimedean and exceptional finite coordinates, once the omitted
finite coordinates are restricted to their integral lattices. The spherical section
makes the kernel independent of those integral coordinates.
-/

noncomputable section

open NumberField MeasureTheory Set
open scoped Classical NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Global.RankinSelbergGlobal.RectangleTate

attribute [local instance] completionMeasurableSpace completionBorelSpace
  completionSecondCountable completionLocallyCompact rectMeasurableSpace rectBorelSpace
  offMeasurableSpace offBorelSpace offSecondCountable offOpen offPartSC offPartBorel

variable {F : Type u} [Field F] [NumberField F] {S : Finset (FinitePlace F)} {k m : ℕ}

/-- The product measure on the real, complex and selected finite matrix coordinates. -/
def semilocalMeasure (μR : {v : InfinitePlace F // v.IsReal} → Measure ℝ)
    (μC : {v : InfinitePlace F // v.IsComplex} → Measure ℂ)
    (ν : ∀ v : S, Measure (FiniteCompletion F v.1)) :
    Measure ((RealPart F k m × ComplexPart F k m) × LocalPart F S k m) :=
  ((Measure.pi fun v => Measure.pi fun _ : Fin k => Measure.pi fun _ : Fin m => μR v).prod
      (Measure.pi fun w => Measure.pi fun _ : Fin k => Measure.pi fun _ : Fin m => μC w)).prod
    (Measure.pi fun v => Measure.pi fun _ : Fin k => Measure.pi fun _ : Fin m => ν v)

variable [CompactSpace (AdeleQuotient F)]

/-- A function of the selected coordinates integrates over the integral locus outside `S`
against the semilocal product measure whenever the covolume normalization scalar is one. -/
theorem setIntegral_rectIntegralOutside_eq_semilocal
    (μR : {v : InfinitePlace F // v.IsReal} → Measure ℝ)
    (μC : {v : InfinitePlace F // v.IsComplex} → Measure ℂ)
    (ν : ∀ v : S, Measure (FiniteCompletion F v.1))
    [∀ v, (μR v).IsAddHaarMeasure] [∀ w, (μC w).IsAddHaarMeasure]
    [∀ v, (ν v).IsAddHaarMeasure]
    (hscalar : scalar (k := k) (m := m) μR μC ν = 1)
    (G : (RealPart F k m × ComplexPart F k m) × LocalPart F S k m → ℂ) :
    ∫ x in rectIntegralOutside F k m S, G (theta F S k m x).1 ∂rectangleMeasure F k m =
      ∫ p, G p ∂semilocalMeasure μR μC ν := by
  have hoff : MeasurableSet (offSet F S k m) := measurableSet_offSet F S k m
  have hpre : rectIntegralOutside F k m S = (fun x => (theta F S k m x).2) ⁻¹'
      offSet F S k m := Set.ext fun x => mem_rectIntegralOutside_iff x
  have hcut : MeasurableSet (rectIntegralOutside F k m S) := by
    rw [hpre]
    exact (measurableEmbedding_theta F S k m).measurable.snd hoff
  let H : OffPart F S k m → ℂ := (offSet F S k m).indicator fun _ => 1
  have hpoint : (rectIntegralOutside F k m S).indicator (fun x => G (theta F S k m x).1) =
      fun x => G (theta F S k m x).1 * H (theta F S k m x).2 := by
    funext x
    dsimp only [H]
    by_cases hx : x ∈ rectIntegralOutside F k m S
    · rw [indicator_of_mem hx, indicator_of_mem ((mem_rectIntegralOutside_iff x).mp hx),
        mul_one]
    · rw [indicator_of_notMem hx,
        indicator_of_notMem (fun h => hx ((mem_rectIntegralOutside_iff x).mpr h)), mul_zero]
  have hint : ∫ y, H y ∂offMeasure F S k m = 1 := by
    dsimp only [H]
    rw [integral_indicator_const _ hoff, Measure.real, offMeasure_offSet,
      ENNReal.toReal_one, one_smul]
  rw [← integral_indicator hcut, hpoint,
    integral_theta μR μC ν (fun p => G p.1 * H p.2), hscalar]
  change (((1 : ℝ≥0) : ℝ) : ℂ) *
    (∫ p, G p.1 * H p.2 ∂(semilocalMeasure μR μC ν).prod (offMeasure F S k m)) =
      ∫ p, G p ∂semilocalMeasure μR μC ν
  let PR := Measure.pi fun v => Measure.pi fun _ : Fin k => Measure.pi fun _ : Fin m => μR v
  let PC := Measure.pi fun w => Measure.pi fun _ : Fin k => Measure.pi fun _ : Fin m => μC w
  let PS := Measure.pi fun v => Measure.pi fun _ : Fin k => Measure.pi fun _ : Fin m => ν v
  have : ∀ w, SigmaFinite (Measure.pi fun _ : Fin k => Measure.pi fun _ : Fin m => μC w) :=
    fun _ => inferInstance
  have : SigmaFinite PR := inferInstance
  have : SigmaFinite PC := inferInstance
  have : SigmaFinite PS := inferInstance
  have : SigmaFinite (semilocalMeasure (k := k) (m := m) μR μC ν) :=
    inferInstanceAs (SigmaFinite ((PR.prod PC).prod PS))
  have : SigmaFinite (offMeasure F S k m) := by
    unfold offMeasure
    infer_instance
  rw [NNReal.coe_one, Complex.ofReal_one, one_mul, integral_prod_mul, hint, mul_one]

end Langlands.Global.RankinSelbergGlobal.RectangleTate

namespace Langlands.Global.GeneralLinearResidual

open CuspidalPairEisenstein CuspidalPairEisenstein.OpenCellExhaustion
open CuspidalPairEisenstein.Oneplace (comp)
open CuspidalPairEisensteinSemilocalNumerator (isOpen_integralOutside)
open Automorphic (CuspidalOperatorRealization)
open FiniteAdelicGL (localIntegral)
open RankinSelbergGlobal (rectangleMeasure rectIntegralOutside)
open RankinSelbergGlobal.RectangleTate
open Langlands.Global.CompletionPadic (padicField topologicalData)
open ClassFieldTheory.Global.RelativeWeilGroup (IsCanonicalFiniteAdditiveComponent)
open HeckeFunctionalEquation (IsRealAdditiveComponent IsComplexAdditiveComponent)
open FunctionalEquationComparison (FiniteAdditiveSupport)
open FunctionalEquationComparison.RelativeWeilEngine (ofCanonicalCharacter)

attribute [local instance] completionMeasurableSpace completionBorelSpace
  completionSecondCountable completionLocallyCompact rectMeasurableSpace rectBorelSpace
  offMeasurableSpace offBorelSpace offSecondCountable offOpen

variable {F : Type u} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
  {r t : ℕ} {S : Finset (FinitePlace F)}

local notation "N" => r + t + 2
local notation "Mat" => Matrix (Fin (t + 1)) (Fin (r + 1)) (Adeles F)
local notation "Split" => TateSpace F S (t + 1) (r + 1)
local notation "θ" => theta F S (t + 1) (r + 1)

/-- At a point integral outside `S`, the restricted ordinary block-swap integral is
the integral over the selected coordinates for the self-dual product measure. The omitted
coordinates are set to zero in the kernel. -/
theorem setIntegral_blockSwapTwistedKernel_eq_selfDual
    {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
    {φ : AdelicGL F N → ℂ} (hφ : IsSection T T' φ)
    (hsph : IsSphericalOutside F r t S φ) (s : ℂ)
    {g : AdelicGL F N} (hg : ∀ v ∉ S, comp F N v g ∈ localIntegral F N v)
    (ψ : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles F))
    (hdiag : ∀ x : F, ψ (algebraMap F (Adeles F) x) = 1)
    (hsupp : FiniteAdditiveSupport ψ S)
    (aR : {v : InfinitePlace F // v.IsReal} → ℝˣ)
    (haR : ∀ v, IsRealAdditiveComponent ψ v.1 v.2 (aR v))
    (aC : {v : InfinitePlace F // v.IsComplex} → ℂˣ)
    (haC : ∀ v, IsComplexAdditiveComponent ψ v.1 v.2 (aC v))
    (ψv : ∀ v : FinitePlace F, Correspondence.NontrivialAdditiveCharacter (padicField v))
    (hψv : ∀ v, IsCanonicalFiniteAdditiveComponent ψ v (ψv v))
    (μ : ∀ v : FinitePlace F, LocalFactor.PadicAbelian.SelfDualHaar (topologicalData v)
      (ofCanonicalCharacter v (ψv v))) :
    ∫ x in integralOutside F r t S, blockSwapTwistedKernel φ s g x
        ∂rectangleMeasure F (t + 1) (r + 1) =
      ∫ p, blockSwapTwistedKernel φ s g ((θ).symm (p, 0))
        ∂semilocalMeasure
          (fun v => (RankinSelbergGlobal.ArchimedeanLocal.realSelfDualMeasure (aR v)).measure)
          (fun v => (RankinSelbergGlobal.ArchimedeanLocal.complexSelfDualMeasure (aC v)).measure)
          (fun v : S => (μ v.1).val.measure) := by
  let μR v := (RankinSelbergGlobal.ArchimedeanLocal.realSelfDualMeasure (aR v)).measure
  let μC v := (RankinSelbergGlobal.ArchimedeanLocal.complexSelfDualMeasure (aC v)).measure
  let ν : ∀ v : S, Measure (FiniteCompletion F v.1) := fun v => (μ v.1).val.measure
  have hν : ∀ v : S, (ν v).IsAddHaarMeasure := fun v => (μ v.1).val.isAddHaar
  have hsc := scalar_eq_one (k := t + 1) (m := r + 1) μR μC ν
    (selfDual_archVolume_mul_prod_eq_one ψ hdiag S hsupp aR haR aC haC ψv hψv μ)
  have hcut : integralOutside F r t S = rectIntegralOutside F (t + 1) (r + 1) S := rfl
  change _ = ∫ p, blockSwapTwistedKernel φ s g ((θ).symm (p, 0))
    ∂semilocalMeasure μR μC ν
  rw [hcut, ← setIntegral_rectIntegralOutside_eq_semilocal μR μC ν hsc]
  refine setIntegral_congr_fun ((isOpen_integralOutside S).measurableSet) fun x hx => ?_
  let Z : Mat := (θ).symm (0, (θ x).2)
  have hZ : θ Z = (0, (θ x).2) := (θ).apply_symm_apply _
  have hsplit : (θ).symm ((θ x).1, 0) + Z = x := by
    apply (θ).injective
    rw [map_add, (θ).apply_symm_apply, hZ]
    exact Prod.ext (add_zero _) (zero_add _)
  have hZarch : ∀ i j, (Z i j).1 = 0 := by
    intro i j
    apply (InfiniteAdeleRing.ringEquiv_mixedSpace F).injective
    rw [map_zero]
    exact Prod.ext
      (funext fun v => congrArg (fun q : Split => q.1.1.1 v i j) hZ)
      (funext fun v => congrArg (fun q : Split => q.1.1.2 v i j) hZ)
  have hZS : ∀ v ∈ S, matrixComponent v Z = 0 := by
    intro v hv
    funext i j
    exact congrArg (fun q : Split => q.1.2 ⟨v, hv⟩ i j) hZ
  have hZint : ∀ v ∉ S, ∀ i j, matrixComponent v Z i j ∈ v.adicCompletionIntegers F := by
    intro v hv i j
    have hcomp : matrixComponent v Z i j = matrixComponent v x i j :=
      congrArg (fun q : Split => q.2 i j ⟨v, hv⟩) hZ
    rw [hcomp]
    exact (mem_integralOutside_iff r t S x).1 hx v hv i j
  calc
    blockSwapTwistedKernel φ s g x =
        blockSwapTwistedKernel φ s g ((θ).symm ((θ x).1, 0) + Z) :=
      congrArg _ hsplit.symm
    _ = _ := blockSwapTwistedKernel_add_of_integral hφ hsph s hg _ hZarch hZS hZint

end Langlands.Global.GeneralLinearResidual
