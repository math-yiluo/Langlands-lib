import Langlands.Covering.KazhdanPatterson.KPMixedTransferredComparisonStatement
import Langlands.Covering.KazhdanPatterson.KPLinearTypeWords
import Langlands.Covering.KazhdanPatterson.KPInfiniteCorrelationSpan

/-! # Linearity in the infinite kernel and comparison on correlations -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option Elab.async false
set_option maxRecDepth 8192
noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Global GeneralLinear Automorphic NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity CompletionPadic
open Langlands.Unramified

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
open HarmonicAnalysis Classical
open NormalizedTwoCocycle.Extension (projection)

open Langlands.TraceFormula Langlands.Global.ArchimedeanGL Langlands.Analysis.OperatorIdeals
open Langlands.Automorphic.DiscreteHeckeIsolation Langlands.Automorphic.OperatorDeterminantSlice
open GeneralLinearLocalChart
open _root_.CategoryTheory _root_.AlgebraicGeometry
open Langlands.GroupScheme

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

open Langlands.TraceFormula.ArchimedeanUnitary
attribute [local instance] kpLinearFactorsCuspidalComplete
private local instance (p : Global.FinitePlace K) : TotallyDisconnectedSpace
    (PlaceGroupPoints K (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1))
      (CommRingCat.of K)) (.inr p)) := GeneralLinearLocalChart.totallyDisconnectedSpace K r p

private local instance : MeasurableSpace (InfiniteAdelicGL K (r + 1)) :=
  ArchimedeanGL.borelMeasurableSpace K (r + 1)
private local instance : BorelSpace (InfiniteAdelicGL K (r + 1)) :=
  ArchimedeanGL.borelMeasurableSpace_borelSpace K (r + 1)
open scoped NNReal _root_.InnerProductSpace

open Langlands.Global.AdelicGroupPoints

open Langlands.Analysis
local notation "Test" => SmoothCompactKernel K (r+1)
local notation "haar∞" => leftHaarMeasure K (r+1)

/-- The ordinary word trace as a linear map in its infinite test. -/
def kpLinearWordMap (V : Finset (Global.FinitePlace K))
    (f : ∀ v : Global.FinitePlace K, SchwartzBruhat (PlaceGroupPoints K
        (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)) (.inr v)))
    (d : KPLinearIndex K r → ℝ) (t : ℝ) :
    Test →ₗ[ℂ] (List ({v // v ∉ V} × Fin (r+2) × Bool) → ℂ) := by
  let A (S : KPLinearIndex K r) := integratedLinearMap haar∞
    (kpLinearInfiniteRepresentation_irreducible S).1 (kpLinearInfiniteOperator_integrated S)
  have ht (S : KPLinearIndex K r) (g : Test) : IsTraceClass (A S g) :=
    kpLinearInfiniteOperator_traceClass S g
  have hs (g : Test) := kpLinearTypeWord_hasSum_of_kernel V f d t
    (fun S => operatorTrace (A S g)) g (fun _ _ => rfl)
  refine { toFun := fun g => kpLinearRestrictedWordTrace V g f d t,
           map_add' := ?_, map_smul' := ?_ }
  · intro g k
    funext l
    refine (hs (g+k) l).unique (((hs g l).add (hs k l)).congr_fun ?_)
    intro S
    simp only [map_add, operatorTrace_add _ _ (ht S g) (ht S k), mul_add, add_mul]
  · intro a g
    funext l
    refine (hs (a • g) l).unique (((hs g l).mul_left a).congr_fun ?_)
    intro S
    simp only [map_smul, operatorTrace_smul _ _ (ht S g)]
    ring

omit [CompactSpace (AdeleQuotient K)] in
private theorem kernel_add {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : InfiniteAdelicGL K (r+1) →* H →L[ℂ] H) (hπ : IsUnitaryRepresentation π) (g k : Test) :
    integratedKernel haar∞ π hπ (g+k) = integratedKernel haar∞ π hπ g + integratedKernel haar∞ π hπ k :=
  map_add (integratedLinearMap haar∞ hπ (integratedKernel_isIntegratedOperator haar∞ π hπ)) g k

omit [CompactSpace (AdeleQuotient K)] in
private theorem kernel_smul {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : InfiniteAdelicGL K (r+1) →* H →L[ℂ] H) (hπ : IsUnitaryRepresentation π) (a : ℂ) (g : Test) :
    integratedKernel haar∞ π hπ (a • g) = a • integratedKernel haar∞ π hπ g :=
  map_smul (integratedLinearMap haar∞ hπ (integratedKernel_isIntegratedOperator haar∞ π hπ)) a g

namespace KPTraceCoverData

variable {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
    (C : KPTraceCoverData hζ (r+1) c) (V : Finset (Global.FinitePlace K))
    (hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
        kpNumberFieldTamePlaces (K := K) n)
    (ϖ : ∀ w : {v // v ∉ V}, (HeightOneSpectrum.adicAbv K w.val).Completionˣ)
    (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c)
    (D : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ)))
set_option quotPrecheck false
local notation "W" => {v // v ∉ V}
local notation "Gv" => fun v : V => (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ).Extension

/-- The genuine word trace as a linear map in its infinite test. -/
def traceTestWordMap :
    letI := C.topology
    letI : ∀ v, TopologicalSpace ((Gv) v) := fun v => (D v).topology
    letI : ∀ v, MeasurableSpace ((Gv) v) := fun _ => borel _
    ∀ (ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift))
      (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (B : Set (Submodule ℂ (Lp ℂ 2 ν))) (δ : Submodule ℂ (Lp ℂ 2 ν) → ℝ) (_t : ℝ)
      (μ : ∀ v, Measure ((Gv) v)) [∀ v, (μ v).IsHaarMeasure]
      (_ft : ∀ v, SchwartzBruhat ((Gv) v)) (_hne : ν ≠ 0) (_hl : C.TraceCentralLabels ν hν B δ),
    Test →ₗ[ℂ] (List (W × Fin (r+2) × Bool) → ℂ) := by
  let := C.topology
  let : ∀ v, TopologicalSpace ((Gv) v) := fun v => (D v).topology
  let : ∀ v, MeasurableSpace ((Gv) v) := fun _ => borel _
  intro ν hν hfin B δ t μ hμ ft hne hl
  let T := C.traceTest hr h1 V D haar∞ ν hν B δ t μ ft
  let U := C.tameWordOperator V hv ϖ hν
  have hs := C.traceLevelSmoothing_of_centralLabels hr h1 V D haar∞ hv ν hν B δ hne hl t
  have ht (g : Test) (l) : IsTraceClass (U l ∘L T g) := isTraceClass_postcomp _ _
    (C.traceTest_traceClass hr h1 V D haar∞ ν hν B δ t μ ft g hs)
  refine { toFun := fun g l => operatorTrace (U l ∘L T g), map_add' := ?_, map_smul' := ?_ }
  · intro g k
    have he : T (g+k) = T g + T k := by
      unfold T traceTest kpLabelTestOperator kpLevelTestOperator kpLabelExtension
      erw [kernel_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
        ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp]
    funext l
    rw [he, ContinuousLinearMap.comp_add, operatorTrace_add _ _ (ht g l) (ht k l)]
    rfl
  · intro a g
    have he : T (a • g) = a • T g := by
      unfold T traceTest kpLabelTestOperator kpLevelTestOperator kpLabelExtension
      erw [kernel_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
        ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp]
    funext l
    rw [he, ContinuousLinearMap.comp_smul, operatorTrace_smul _ _ (ht g l)]
    rfl

end KPTraceCoverData

/-- Transfer on single correlations gives transfer on all infinite kernels,
with the same scale and the same two maps on words. -/
theorem KPGenuineBlockIdentity.of_correlations {n : ℕ} [NeZero n]
    {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} {V : Finset (Global.FinitePlace K)} {a : ℂ}
    (L T : Test →ₗ[ℂ] (List ({v // v ∉ V} × Fin (r+2) × Bool) → ℂ))
    (h : ∀ s, ∃ k, KPGenuineBlockIdentity hζ c V r a (L k) (T (correlation haar∞ s)))
    (g : Test) : ∃ k, KPGenuineBlockIdentity hζ c V r a (L k) (T g) := by
  have hg := kpInfiniteCorrelationSpan g
  induction hg using Submodule.span_induction with
  | mem _ hm => obtain ⟨s,rfl⟩ := hm; exact h s
  | zero =>
    refine ⟨0, ?_⟩
    simp only [KPGenuineBlockIdentity, map_zero, Pi.zero_apply, mul_zero, sub_zero]
    exact KPBlockWordExpansion.zero
  | add g k _ _ hg hk =>
    obtain ⟨x,hx⟩ := hg
    obtain ⟨y,hy⟩ := hk
    refine ⟨x+y, ?_⟩
    unfold KPGenuineBlockIdentity at *
    convert hx.add hy using 1
    funext l
    simp only [map_add, Pi.add_apply]
    ring
  | smul b g _ hg =>
    obtain ⟨x,hx⟩ := hg
    refine ⟨b • x, ?_⟩
    unfold KPGenuineBlockIdentity at *
    convert hx.mul_left b using 1
    funext l
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    ring

end Langlands.KazhdanPatterson
