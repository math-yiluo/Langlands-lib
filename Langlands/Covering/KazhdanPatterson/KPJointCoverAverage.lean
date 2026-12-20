import Langlands.Covering.KazhdanPatterson.KPJointCoverLevel
import Langlands.Covering.KazhdanPatterson.KPGenuineCutoffTrace
import Langlands.Representation.Hecke.NormalizedIndicator
import Langlands.Analysis.HilbertSchmidtIdealProof

/-! # Trace class at joint levels from finite averages of archimedean factors -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option Elab.async false
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson
open Langlands.Analysis.OperatorIdeals

private theorem traceClass_span_squares {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (Z : Submodule ℂ E) [CompleteSpace Z]
    (P A : E →L[ℂ] E)
    (h : let Q := Z.starProjection
         A ∈ Submodule.span ℂ {B | ∃ T : E →L[ℂ] E,
           B = T.adjoint * T ∧ Commute Q T ∧ IsHilbertSchmidt (T * Q)}) :
    IsTraceClass (P * A * Z.starProjection) := by
  let Q := Z.starProjection
  dsimp only at h
  induction h using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨T,rfl,hc,ht⟩ := hB
    have he : star (T * Q) * (T * Q) = T.adjoint * T * Q := by
      rw [← hc.eq, star_mul, (isSelfAdjoint_starProjection Z).star_eq,
        ← mul_assoc, mul_assoc (star T), Z.isIdempotentElem_starProjection.eq,
        mul_assoc, hc.eq, ← mul_assoc]
      rfl
    rw [mul_assoc, ← he]
    exact isTraceClass_postcomp _ P (hilbertSchmidtProductTraceClass E E _ _ ht
      (isHilbertSchmidt_adjoint (T * Q) ht))
  | zero => simp only [mul_zero, zero_mul, isTraceClass_zero]
  | add X Y _ _ hx hy =>
    rw [mul_add, add_mul]
    exact isTraceClass_add _ _ hx hy
  | smul a X _ hx =>
    rw [mul_smul_comm, smul_mul_assoc]
    exact isTraceClass_smul _ _ hx

namespace KPTraceCoverData
open _root_.MeasureTheory Global KTheory GlobalClassFieldTheory.Reciprocity IsDedekindDomain
open Langlands.Analysis Langlands.TraceFormula Langlands.HarmonicAnalysis RestrictedTensor
open NormalizedTwoCocycle.Extension (projection inl)
open scoped Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ 2 0)
local notation "D" => C.datum
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels

variable {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
    (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [hfin : IsFiniteMeasure ν]
    (V : Finset (FinitePlace K))
local notation "H" => Lp ℂ 2 ν
local notation "π" => kpL2RightAction ν hν
local notation "R" => kpL2BoundedAction hν
local notation "Y" => kpFiniteAdelicCover D
local notation "W" => {v : FinitePlace K // v ∉ V}
local notation "U" => kpJointTail (D).liftedLevel V
open KPArchRadial Langlands.Covering.CentralCover BaseChange
open NumberField hiding FinitePlace InfinitePlace
local notation "σ" => fun v : V => kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ
local notation "G" => fun v : V => ((σ) v).Extension
local notation "j" => fun v : V => kpFinitePlaceTwistedAdelicEmbedding hζ v.val 0 C.hc C.ρ C.hJ C.s C.hs
local notation "j₀" => fun w : W => kpFinitePlaceTwistedAdelicEmbedding hζ w.val 0 C.hc C.ρ C.hJ C.s C.hs
variable (hv : ∀ w : {v : FinitePlace K // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
    kpNumberFieldTamePlaces (K := K) n) (hV : V.Nonempty)
    (S : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ)))
local notation "X" => kpGenuineOutsideSpace hν C.ε.val j₀ (C.outsideLevel V hv)
local notation "top" => fun v : V => (S v).topology
local notation "tg" => fun v : V => (S v).isTopologicalGroup
open Langlands.Hecke
local notation "M" => C.jointCoverBase hν
private local instance : CompleteSpace M := (C.jointCoverBase_closed hν).completeSpace_coe
private local instance : CompleteSpace X :=
  (kpGenuineOutsideSpace_closed hν C.ε.val j₀ (C.outsideLevel V hv)).completeSpace_coe
variable [MeasurableSpace (kpFiniteAdelicCover C.datum)] [BorelSpace (kpFiniteAdelicCover C.datum)]
    (η : Measure (kpFiniteAdelicCover C.datum)) [η.IsHaarMeasure]
    (L : OpenSubgroup (kpFiniteAdelicCover C.datum)) (hL : IsCompact (L : Set (kpFiniteAdelicCover C.datum)))
local notation "b" => HeckeAlgebra.normalizedIndicator η L hL

/-- Apply the specified operator to the genuine discrete input and then
average over a compact open subgroup in the finite cover. -/
def jointLevelAverage (T : H →L[ℂ] H) : H →L[ℂ] H :=
  C.jointCoverDiscrete hν
    (C.finiteCoverAction hν η b ((HeckeAlgebra.toTestFunction η b).integrable η) * T)

theorem jointLevelAverage_apply (T : H →L[ℂ] H) (x : H) :
    C.jointLevelAverage hν η L hL T x = ∫ y : Y, b y • R y.val (T ((M).starProjection x)) ∂η := rfl

theorem jointLevelAverage_fixed (T : H →L[ℂ] H) (x : H) (hx : x ∈ M)
    (hf : ∀ y ∈ L, R y.val (T x) = T x) :
    C.jointLevelAverage hν η L hL T x = T x := by
  rw [jointLevelAverage_apply, Submodule.starProjection_eq_self_iff.mpr hx]
  have he (y : Y) : b y • R y.val (T x) =
      ((η.real (L : Set Y) : ℂ)⁻¹) • (L : Set Y).indicator (fun _ => T x) y := by
    by_cases hy : y ∈ L
    · simp [HeckeAlgebra.normalizedIndicator_apply,hy,hf y hy]
    · simp [HeckeAlgebra.normalizedIndicator_apply,hy]
  simp_rw [he]
  rw [integral_smul,integral_indicator L.isOpen.measurableSet,setIntegral_const,
    ← Complex.coe_smul,inv_smul_smul₀ (HeckeAlgebra.compactOpen_complex_mass_ne_zero η L hL)]

variable [MeasurableSpace (kpPureArchimedeanSubgroup C.datum)]
    [BorelSpace (kpPureArchimedeanSubgroup C.datum)] (β : Measure (kpPureArchimedeanSubgroup C.datum))
local notation "Z" => kpPureArchimedeanSubgroup D

omit [MeasurableSpace (kpFiniteAdelicCover C.datum)] [BorelSpace (kpFiniteAdelicCover C.datum)] in
private theorem jointFixed_arch_comm (A : ∀ v : V, Set ((kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ).Extension))
    (φ : kpPureArchimedeanSubgroup C.datum → ℂ) (hφ : Integrable φ β) :
    Commute (kpJointFixedProjection R j X A) (C.genuineArchKernel hν β φ hφ) := by
  let J := kpJointFixedSpace R j X A
  have : CompleteSpace J := (kpJointFixedSpace_closed R j X A
    (kpGenuineOutsideSpace_closed hν C.ε.val j₀ (C.outsideLevel V hv))).completeSpace_coe
  have hJ (a : Z) : ∀ x ∈ J, R a.val x ∈ J := by
    intro x hx
    refine ⟨kpGenuineOutsideSpace_map hν C.ε.val j₀ (C.outsideLevel V hv) a.val
      (fun w g _ => (C.finite_commute_pureArch w.val g a).symm) _ hx.1, ?_⟩
    intro p g hg
    exact (DFunLike.congr_fun ((C.finite_commute_pureArch p.val g a).map R).eq x).trans
      (congrArg (R a.val) (hx.2 p g hg))
  change Commute J.starProjection _
  unfold genuineArchKernel
  apply integratedIsometricAction_comm
  intro a
  let ρ := (π).comp (Z).subtype
  exact ContinuousLinearMap.ext fun x => starProjection_map_comm ρ
    (fun g y => (kpL2RightTranslate ν hν g.val).norm_map y) (Q := J) hJ a x

include hV in
/-- Hilbert–Schmidt estimates for compact open averages of the factors
suffice for genuine trace class at every joint level. -/
theorem genuineLevelTraceClass_of_averages (A : H →L[ℂ] H)
    (h : ∀ (L : OpenSubgroup Y) (hL : IsCompact (L : Set Y)),
      A ∈ Submodule.span ℂ {B | ∃ (φ : Z → ℂ) (hφ : Integrable φ β),
        let T := C.genuineArchKernel hν β φ hφ
        B = T.adjoint * T ∧ IsHilbertSchmidt (C.jointLevelAverage hν η L hL T)}) :
    letI : ∀ v : V, TopologicalSpace ((G) v) := top
    haveI : ∀ v : V, IsTopologicalGroup ((G) v) := tg
    KPGenuineLevelTraceClass («G» := G) hν C.ε.val j₀ (C.outsideLevel V hv) j A := by
  let : ∀ v : V, TopologicalSpace ((G) v) := top
  have : ∀ v : V, IsTopologicalGroup ((G) v) := tg
  intro W₁
  obtain ⟨L₁,hl,hfix⟩ := C.exists_jointCoverLevel hν V hv hV S W₁
  let J := kpJointFixedSpace R j X (fun v => W₁ v)
  have : CompleteSpace J := (kpJointFixedSpace_closed R j X (fun v => W₁ v)
    (kpGenuineOutsideSpace_closed hν C.ε.val j₀ (C.outsideLevel V hv))).completeSpace_coe
  apply traceClass_span_squares J (X).starProjection A
  refine Submodule.span_mono ?_ (h L₁ hl)
  rintro B ⟨φ,hφ,he,ht⟩
  let T := C.genuineArchKernel hν β φ hφ
  have hc : Commute J.starProjection T := C.jointFixed_arch_comm hν V hv β (fun v => W₁ v) φ hφ
  refine ⟨T,he,hc,?_⟩
  have hq : (C.jointLevelAverage hν η L₁ hl T).comp J.starProjection = T * J.starProjection := by
    ext1 x
    have hm : T (J.starProjection x) ∈ J := by
      apply Submodule.starProjection_eq_self_iff.mp
      exact (DFunLike.congr_fun hc.eq _).trans (congrArg T
        (Submodule.starProjection_eq_self_iff.mpr (J.starProjection_apply_mem x)))
    exact C.jointLevelAverage_fixed hν η L₁ hl T _ (J.starProjection_apply_mem x).1.1
      (fun y hy => hfix y hy _ hm)
  rw [← hq]
  exact isHilbertSchmidt_precomp _ _ ht

end KPTraceCoverData
end Langlands.KazhdanPatterson
