import Langlands.Covering.KazhdanPatterson.KPJointCoverPeriodModel
import Langlands.Covering.KazhdanPatterson.KPRankTwoOrdinaryRows
import Langlands.Covering.KazhdanPatterson.KPGenuineCutoffLimit

/-! # Splitting a quotient diagonal in a unitary model -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.Analysis.OperatorIdeals Langlands.Automorphic.GroupSchemeFunctions

variable {X E : Type*} [MeasurableSpace X] [TopologicalSpace X] {τ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {U : Lp ℂ 2 τ ≃ₗᵢ[ℂ] E} {S T : E →L[ℂ] E} {k m : X → E}

/-- Continuous row vectors of an operator, expressed in the Hilbert space
identified with the quotient's `L²` by `U`. -/
def HasPeriodRows (U : Lp ℂ 2 τ ≃ₗᵢ[ℂ] E) (S : E →L[ℂ] E) (k : X → E) : Prop :=
  Continuous k ∧ ∀ v : E, ⇑(U.symm (S v)) =ᵐ[τ] fun x => inner ℂ (k x) v

theorem HasContinuousDiagonal.exists_periodRows {d : X → ℂ}
    (hs : HasContinuousDiagonal (isometryConj U.symm S) d) :
    ∃ k, HasPeriodRows U S k := by
  obtain ⟨k, hk, h, _⟩ := hs
  refine ⟨U ∘ k, U.continuous.comp hk, fun v => ?_⟩
  simpa only [isometryConj_apply, Function.comp_apply, LinearIsometryEquiv.inner_map_eq_flip]
    using h (U.symm v)

theorem HasPeriodRows.cutoff [T2Space X] [BorelSpace X] [IsFiniteMeasureOnCompacts τ]
    [TopologicalSpace.SeparableSpace E]
    (hs : HasPeriodRows U S k) {D : Set X} (hD : IsCompact D) :
    HasCutoffRows ((U.symm : E →L[ℂ] Lp ℂ 2 τ) ∘L S) k D := by
  let : IsFiniteMeasure (τ.restrict D) := ⟨by rw [Measure.restrict_apply_univ]; exact hD.measure_lt_top⟩
  refine ⟨?_, fun v => (hs.2 v).filter_mono (ae_mono Measure.restrict_le_self)⟩
  obtain ⟨M, hM⟩ := hD.exists_bound_of_continuousOn hs.1.continuousOn
  exact (memLp_top_of_bound hs.1.aestronglyMeasurable M
    ((ae_restrict_mem hD.measurableSet).mono hM)).mono_exponent le_top

variable [CompleteSpace E]

theorem HasPeriodRows.diagonal (hs : HasPeriodRows U S k) (ht : HasPeriodRows U T m) :
    HasContinuousDiagonal (isometryConj U.symm (S * T.adjoint))
      (fun x => inner ℂ (k x) (m x)) := by
  refine ⟨fun x => U.symm (T (k x)), U.symm.continuous.comp (T.continuous.comp hs.1),
    fun v => ?_, fun x => ?_⟩
  · simp only [LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.symm_symm,
      ← ContinuousLinearMap.adjoint_inner_right]
    exact hs.2 (T.adjoint (U v))
  exact ⟨_, ht.1.inner continuous_const, ht.2 (k x), (inner_conj_symm _ _).symm⟩

open private cutoff_sandwich from Langlands.Covering.KazhdanPatterson.KPRankTwoOrdinaryRows

omit [TopologicalSpace X] in
private theorem row_product (P : Submodule ℂ E) [CompleteSpace P]
    (hT : Commute P.starProjection T.adjoint) :
    (((U.symm : E →L[ℂ] Lp ℂ 2 τ) ∘L S) ∘L P.subtypeL) ∘L
      (((U.symm : E →L[ℂ] Lp ℂ 2 τ) ∘L T) ∘L P.subtypeL).adjoint =
        isometryConj U.symm (S * T.adjoint * P.starProjection) := by
  rw [ContinuousLinearMap.adjoint_comp, Submodule.adjoint_subtypeL,
    ContinuousLinearMap.adjoint_comp, LinearIsometryEquiv.adjoint_eq_symm, mul_assoc, ← hT.eq]
  rfl

/-- Separate the trace-class contribution of `P` on each compact cutoff. -/
theorem HasPeriodRows.split [T2Space X] [BorelSpace X] [IsFiniteMeasureOnCompacts τ]
    [TopologicalSpace.SeparableSpace E] (hs : HasPeriodRows U S k) (ht : HasPeriodRows U T m)
    (P : Submodule ℂ E) [CompleteSpace P] (hT : Commute P.starProjection T.adjoint)
    (hc : IsTraceClass (S * T.adjoint * P.starProjection)) {D : Set X} (hD : IsCompact D) :
    (∫ x in D, inner ℂ (k x) (m x) ∂τ) =
      operatorTrace (quotientL2Indicator hD.measurableSet ∘L
        isometryConj U.symm (S * T.adjoint * P.starProjection)) +
      ∫ x in D, inner ℂ (Pᗮ.orthogonalProjectionOnto (k x))
        (Pᗮ.orthogonalProjectionOnto (m x)) ∂τ := by
  have ha := hs.cutoff hD
  have hb := ht.cutoff hD
  obtain ⟨_, hi, he⟩ := (ha.submodule P).trace (hb.submodule P) hD.measurableSet
  have hj := ((ha.submodule Pᗮ).trace (hb.submodule Pᗮ) hD.measurableSet).2.1
  rw [← ContinuousLinearMap.comp_assoc (_ ∘L P.subtypeL), row_product P hT,
    cutoff_sandwich _ (isTraceClass_isometryConj U.symm _ hc) hD.measurableSet] at he
  rw [he]
  erw [← integral_add hi hj]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    simp only [Function.comp_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
    rw [← inner_add_right, ← Submodule.starProjection_apply, ← Submodule.starProjection_apply,
      Submodule.starProjection_add_starProjection_orthogonal]

omit [TopologicalSpace X] in
theorem periodTrace_tendsto (U : Lp ℂ 2 τ ≃ₗᵢ[ℂ] E) {α : Type*} {l : Filter α}
    {D : α → Set X} (hD : ∀ i, MeasurableSet (D i)) (hτ : Tendsto (fun i => τ (D i)ᶜ) l (𝓝 0))
    (hc : IsTraceClass S) :
    Tendsto (fun i => operatorTrace (quotientL2Indicator (hD i) ∘L isometryConj U.symm S)) l
      (𝓝 (operatorTrace S)) := by
  have h := kpIndicator_trace_tendsto hD hτ _ (isTraceClass_isometryConj U.symm _ hc)
  rwa [operatorTrace_isometryConj _ _ hc] at h

end Langlands.KazhdanPatterson.RankTwoMoments
