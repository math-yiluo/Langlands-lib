import Langlands.Analysis.ContinuousOperatorKernelHilbertSchmidt
import Langlands.Analysis.OperatorTraceStrongContinuity
import Langlands.Analysis.NormalizedAverageApproximation
import Langlands.Covering.KazhdanPatterson.KPGenuineArchKernel

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 3200000

namespace Langlands.KazhdanPatterson

open Filter Langlands.Analysis.OperatorIdeals
open scoped _root_.Topology

section Cutoff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {α : Type*} (l : Filter α) (R : α → E →L[ℂ] E) (A : E →L[ℂ] E)

/-- The positive squares of the truncated maps are eventually trace class with
uniformly bounded trace. -/
def KPBoundedCutoffSquares : Prop :=
  ∃ M : ℝ, ∀ᶠ i in l, let T := R i * A
    IsTraceClass (T.adjoint.comp T) ∧ (operatorTrace (T.adjoint.comp T)).re ≤ M

theorem KPBoundedCutoffSquares.isHilbertSchmidt [l.NeBot]
    (hr : StronglyTendsTo R l 1) (h : KPBoundedCutoffSquares l R A) :
    IsHilbertSchmidt A := by
  obtain ⟨M, hM⟩ := h
  obtain ⟨s, b, _⟩ := exists_hilbertBasis ℂ E
  refine ⟨s, b, summable_of_sum_le (c := M) (fun i => sq_nonneg _) (fun t => ?_)⟩
  have ht : Tendsto (fun i => ∑ j ∈ t, ‖(R i * A) (b j)‖ ^ 2) l
      (𝓝 (∑ j ∈ t, ‖A (b j)‖ ^ 2)) :=
    tendsto_finsetSum _ fun j _ => (hr (A (b j))).norm.pow 2
  apply le_of_tendsto ht
  filter_upwards [hM] with i hi
  let T := R i * A
  obtain ⟨hb, he⟩ := operatorTraceBasis E (T.adjoint.comp T) s b hi.1
  have hs : Summable (fun j => ‖T (b j)‖ ^ 2) := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)] using hb
  apply (hs.sum_le_tsum t (fun _ _ => sq_nonneg _)).trans
  rw [← traceIn_adjoint_comp_re, ← he]
  exact hi.2

variable [l.NeBot]

theorem kpTraceClass_of_cutoff_products (hr : StronglyTendsTo R l 1)
    (Q P : E →L[ℂ] E)
    (h : A ∈ Submodule.span ℂ {T | ∃ B C : E →L[ℂ] E, T = B * C ∧
      Q * (C * Q) = C * Q ∧ KPBoundedCutoffSquares l R (B * Q) ∧
      KPBoundedCutoffSquares l R (C * Q)}) : IsTraceClass (P * A * Q) := by
  induction h using Submodule.span_induction with
  | mem T hT =>
    obtain ⟨B, C, rfl, hQ, hB, hC⟩ := hT
    have hb := KPBoundedCutoffSquares.isHilbertSchmidt l R _ hr hB
    have hc := KPBoundedCutoffSquares.isHilbertSchmidt l R _ hr hC
    rw [mul_assoc, mul_assoc B, ← hQ, ← mul_assoc B]
    exact isTraceClass_postcomp _ P (hilbertSchmidtProductTraceClass E E _ _ hc hb)
  | zero => simp only [mul_zero, zero_mul, isTraceClass_zero]
  | add X Y _ _ hx hy =>
    rw [mul_add, add_mul]
    exact isTraceClass_add _ _ hx hy
  | smul a X _ hx =>
    rw [mul_smul_comm, smul_mul_assoc]
    exact isTraceClass_smul _ _ hx

end Cutoff
end Langlands.KazhdanPatterson

namespace Langlands.KazhdanPatterson.KPTraceCoverData

open _root_.MeasureTheory _root_.MeasureTheory.Measure Langlands.Global NumberField IsDedekindDomain
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Correspondence Langlands.Unramified Langlands.BaseChange
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

open Langlands.TraceFormula.RestrictedTensor Langlands.TraceFormula
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  {ν : letI := C.topology; Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
  (hν : letI := C.topology; IsKPQuotientRightInvariant C.datum C.rationalLift ν)
  [hfin : letI := C.topology; IsFiniteMeasure ν]

local notation "G" => kpPureArchimedeanSubgroup C.datum
local notation "H" => Lp ℂ 2 ν
variable [MeasurableSpace (kpPureArchimedeanSubgroup C.datum)]
  [letI := C.topology; letI := C.datum.adelicTopology; BorelSpace (kpPureArchimedeanSubgroup C.datum)]
  (μ : Measure (kpPureArchimedeanSubgroup C.datum))

variable {W : Type} {J : W → Type} [∀ w, Group (J w)]
  (j : ∀ w, J w →* C.datum.cocycle.Extension) (U : ∀ w, Set (J w))
  {S : Type} {F : S → Type} [∀ p, Group (F p)]
  (ι : ∀ p, F p →* C.datum.cocycle.Extension)
  (ho : ∀ w g, ∀ a : kpPureArchimedeanSubgroup C.datum, Commute (j w g) a.val)
  (hi : ∀ p g, ∀ a : kpPureArchimedeanSubgroup C.datum, Commute (ι p g) a.val)

local notation "π" => kpL2BoundedAction hν
local notation "X" => kpGenuineOutsideSpace hν C.ε.val j U

include ho hi in
theorem genuineArchKernel_level (V : ∀ p, Set (F p)) (φ : G → ℂ) (hφ : Integrable φ μ) :
    letI := C.topology
    haveI : CompleteSpace X := (kpGenuineOutsideSpace_closed hν C.ε.val j U).completeSpace_coe
    let Q := kpJointFixedProjection π ι X V
    let B := C.genuineArchKernel hν μ φ hφ
    Q * (B * Q) = B * Q := by
  let := C.topology
  let := C.datum.adelicTopology
  have hX := kpGenuineOutsideSpace_closed hν C.ε.val j U
  have : CompleteSpace X := hX.completeSpace_coe
  let Y := kpJointFixedSpace π ι X V
  have hY : IsClosed (Y : Set H) := kpJointFixedSpace_closed _ _ _ _ hX
  have : CompleteSpace Y := hY.completeSpace_coe
  let Q := kpJointFixedProjection π ι X V
  refine ContinuousLinearMap.ext fun x => kpJointFixedProjection_eq_self π ι X V ?_
  have hx : Q x ∈ Y := Y.starProjection_apply_mem x
  change C.genuineArchKernel hν μ φ hφ (Q x) ∈ Y
  unfold genuineArchKernel
  rw [integratedIsometricAction_apply]
  apply NormalizedAverage.integral_mem_of_isClosed Y hY
    (isometricActionIntegrand_integrable μ _ (C.pureArchAction_norm hν) (by
      have := C.group
      have : SecondCountableTopology G :=
        (kpPureArchimedeanCover K n (r+1) _ C.datum C.levels C.proj).2.2.1
      exact fun y => (C.continuous_pureArchAction hν y).aestronglyMeasurable) φ hφ (Q x))
  intro a
  refine Y.smul_mem _ ⟨kpGenuineOutsideSpace_map hν C.ε.val j U a.val
    (fun w g _ => (ho w g a).symm) _ hx.1, ?_⟩
  intro p g hg
  exact (DFunLike.congr_fun ((hi p g a).map π).eq (Q x)).trans
    (congrArg (π a.val) (hx.2 p g hg))

open Filter
variable [∀ p, TopologicalSpace (F p)]

include ho hi in
/-- Uniform cutoff bounds for the integrated factors of a finite linear
combination of products suffice for genuine fixed-level trace class. -/
theorem genuineLevelTraceClass_of_cutoff {α : Type*} (l : Filter α) [l.NeBot]
    (R : α → H →L[ℂ] H) (hr : StronglyTendsTo R l 1) (A : H →L[ℂ] H)
    (h : letI := C.topology
         haveI : CompleteSpace X := (kpGenuineOutsideSpace_closed hν C.ε.val j U).completeSpace_coe
         ∀ V : ∀ p, OpenSubgroup (F p),
         let Q := kpJointFixedProjection π ι X (fun p => V p)
         A ∈ Submodule.span ℂ {T | ∃ (φ ψ : G → ℂ) (hφ : Integrable φ μ) (hψ : Integrable ψ μ),
            let B := C.genuineArchKernel hν μ φ hφ
            let D := C.genuineArchKernel hν μ ψ hψ
            T = B * D ∧ KPBoundedCutoffSquares l R (B * Q) ∧ KPBoundedCutoffSquares l R (D * Q)}) :
    letI := C.topology
    KPGenuineLevelTraceClass hν C.ε.val j U ι A := by
  let := C.topology
  have : CompleteSpace X := (kpGenuineOutsideSpace_closed hν C.ε.val j U).completeSpace_coe
  intro V
  apply kpTraceClass_of_cutoff_products l R A hr
  refine Submodule.span_mono ?_ (h V)
  rintro T ⟨φ, ψ, hφ, hψ, he, hb, hd⟩
  exact ⟨_, _, he, C.genuineArchKernel_level hν μ j U ι ho hi (fun p => V p) ψ hψ, hb, hd⟩

end Langlands.KazhdanPatterson.KPTraceCoverData
