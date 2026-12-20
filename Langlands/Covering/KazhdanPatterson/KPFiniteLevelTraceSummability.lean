import Langlands.Covering.KazhdanPatterson.KPArchimedeanSmoothing
import Langlands.TraceFormula.RestrictedTensor.Projection
import Langlands.TraceFormula.AdelicFactorizationLocalControl

/-! # Trace summability at a fixed finite level -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open MeasureTheory Filter
open scoped InnerProductSpace

namespace Langlands.KazhdanPatterson
open Langlands.Analysis.OperatorIdeals Langlands.Analysis
open Langlands.Global Langlands.Global.ArchimedeanGL Langlands.Archimedean
open Langlands.TraceFormula Langlands.TraceFormula.RestrictedTensor Langlands.TraceFormula.ArchimedeanUnitary

variable {J E H : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (μ : Measure E) (W : J → Submodule ℂ H) [∀ i, CompleteSpace (W i)]
  [∀ i, TopologicalSpace.SeparableSpace (W i)] (ho : Pairwise fun i j => W i ⟂ W j)
  (B : ∀ i, E → W i →L[ℂ] W i)
  (hm : ∀ i y z, AEStronglyMeasurable (fun x => ⟪y,B i x z⟫_ℂ) μ)
  (b : E → ℝ) (hb : ∀ᵐ x ∂μ, 0 ≤ b x) (hB : ∀ i, ∀ᵐ x ∂μ, ‖B i x‖ ≤ b x)
  (q : ℕ) (hi : Integrable (fun x => b x * (1 + ‖x‖) ^ (-(q : ℝ))) μ)

include ho hm hb hB hi in
/-- A uniformly bounded right factor only needs measurability on each vector. -/
theorem KPTraceSummable.of_rapid_right {S : E → H →L[ℂ] H} (hS : S ∈ kpRapidTrace E H)
    (Q : E → H →L[ℂ] H) (hQ : ∀ z, AEStronglyMeasurable (fun x => Q x z) μ)
    (C : ℝ) (hc : 0 ≤ C) (hC : ∀ x, ‖Q x‖ ≤ C) :
    KPTraceSummable (J := J) (E := fun _ => E) (H := fun i => W i) (fun _ => μ)
      (fun i x => B i x ∘L orthogonalCompression (W i) (S x ∘L Q x)) := by
  obtain ⟨D,_,hD⟩ := hS.2 q
  have hmeas (z : H) : AEStronglyMeasurable (fun x => S x (Q x z)) μ := by
    have h : Continuous (fun p : (H →L[ℂ] H) × H => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    exact h.comp_aestronglyMeasurable (hS.1.aestronglyMeasurable.prodMk (hQ z))
  have ht (x : E) : HasTracePairingBound (S x ∘L Q x) (C * (D * (1 + ‖x‖) ^ (-(q : ℝ)))) := by
    have hs := hD x
    refine ⟨isTraceClass_precomp _ _ hs.1,mul_nonneg hc hs.2.1,fun A => ?_⟩
    have he : operatorTrace (A ∘L (S x ∘L Q x)) = operatorTrace ((Q x ∘L A) ∘L S x) :=
      (operatorTraceCyclicity H H (S x) A (Q x) hs.1).2.2.trans
        (operatorTraceCyclicity H H (S x) (Q x ∘L A) (ContinuousLinearMap.id ℂ H) hs.1).2.2.symm
    rw [he, ← mul_assoc, mul_comm ‖A‖]
    exact (hs.2.2 _).trans (mul_le_mul_of_nonneg_right
      (((Q x).opNorm_comp_le A).trans (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))) hs.2.1)
  let A : KPTraceField (H := H) μ := {
    S := fun x => S x ∘L Q x
    c := fun x => C * (D * (1 + ‖x‖) ^ (-(q : ℝ)))
    measurable := hmeas
    bound := Eventually.of_forall ht }
  refine A.traceSummable W ho B b hb hB hm (hi.const_mul (C * D)) (Eventually.of_forall fun x => ?_)
  dsimp only [A]
  exact le_of_eq (by ring)

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
  [MeasurableSpace (InfiniteAdelicGL K n)] [BorelSpace (InfiniteAdelicGL K n)]
  {D : Type*} [Group D] [MeasurableSpace D] [MeasurableMul D]

/-- Rapid Hilbert–Schmidt decay for archimedean smoothing restricted on the
right to the vectors fixed by a given finite level. -/
def IsKPRapidAtLevel (m : Measure (InfiniteAdelicGL K n)) [m.IsHaarMeasure]
    (π : E → (InfiniteAdelicGL K n) →* (H →L[ℂ] H)) (hπ : ∀ x, IsUnitaryRepresentation (π x))
    (τ : E → D →* (H →L[ℂ] H)) (U : Subgroup D) : Prop :=
  ∀ a, kpSmoothedKernel m π hπ (fun x => fixedProjection ((τ x).comp U.subtype)) a ∈
    kpRapidHilbertSchmidt E H

include ho hm hb hB hi in
/-- One family of level projections suffices for all left invariant finite tests
at that level and all smooth compactly supported archimedean tests. -/
theorem KPTraceSummable.of_finite_level (m : Measure (InfiniteAdelicGL K n)) [m.IsHaarMeasure]
    (π : E → (InfiniteAdelicGL K n) →* (H →L[ℂ] H)) (hπ : ∀ x, IsUnitaryRepresentation (π x))
    (η : Measure D) [SFinite η] [η.IsMulLeftInvariant]
    (τ : E → D →* (H →L[ℂ] H)) (hn : ∀ x d z, ‖τ x d z‖ = ‖z‖)
    (ht : ∀ x z, AEStronglyMeasurable (fun d => τ x d z) η)
    (hj : ∀ z, AEStronglyMeasurable (fun p : E × D => τ p.1 p.2 z) (μ.prod η))
    (U : Subgroup D) (hc : ∀ x g (u : U), π x g ∘L τ x u = τ x u ∘L π x g)
    (ha : IsKPRapidAtLevel m π hπ τ U)
    (f : D → ℂ) (hf : Integrable f η) (hu : ∀ u : U, ∀ d, f (u.val * d) = f d)
    (a : SmoothCompactKernel K n) :
    KPTraceSummable (J := J) (E := fun _ => E) (H := fun i => W i) (fun _ => μ)
      (fun i x => B i x ∘L orthogonalCompression (W i) (kpSmoothedKernel m π hπ
        (fun t => integratedIsometricAction η (τ t) (hn t) (ht t) f hf) a x)) := by
  let P := fun x => fixedProjection ((τ x).comp U.subtype)
  let Q := fun x => integratedIsometricAction η (τ x) (hn x) (ht x) f hf
  have hp (x : E) (g : InfiniteAdelicGL K n) : P x ∘L π x g = π x g ∘L P x := by
    have hiπ (g) (z : H) : ‖π x g z‖ = ‖z‖ :=
      (LinearMap.norm_map_iff_inner_map_map (π x g)).mpr ((hπ x).2 g) z
    exact (comp_fixedProjection_of_commute (τ := (τ x).comp U.subtype) (π x g) (π x g⁻¹)
      (inner_act_left (τ := π x) hiπ g) (hc x g) (hc x g⁻¹)).symm
  have he (x : E) : P x ∘L Q x = Q x := by
    refine ContinuousLinearMap.ext fun z => fixedProjection_eq_self _ (x := Q x z) ?_
    intro u
    exact integratedIsometricAction_leftFixed η (τ x) (hn x) (ht x) f hf u.val (hu u) z
  have hs := kpSmoothedKernel.rapid_of_fixed m π hπ P P hp
    (fun x => fixedProjection_idem _) ha ha a
  have hmQ (z : H) : AEStronglyMeasurable (fun x => Q x z) μ :=
    (hf.aestronglyMeasurable.comp_snd.smul (hj z)).integral_prod_right'
  have h := KPTraceSummable.of_rapid_right μ W ho B hm b hb hB q hi hs Q hmQ (∫ d, ‖f d‖ ∂η)
    (integral_nonneg (fun _ => norm_nonneg _))
    (fun x => integratedIsometricAction_norm_le η (τ x) (hn x) (ht x) f hf)
  simpa only [kpSmoothedKernel,ContinuousLinearMap.comp_assoc,he] using h

end Langlands.KazhdanPatterson
