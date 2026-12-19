import Langlands.Covering.KazhdanPatterson.KPSmoothedTraceSeries
import Langlands.Analysis.TracePairingCompression
import Langlands.Analysis.HilbertSchmidtIntegralKernel

/-! # Varying trace-class factors in the spectral integrals -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open MeasureTheory Filter
open scoped InnerProductSpace

namespace Langlands.KazhdanPatterson
open Langlands.Analysis.OperatorIdeals

variable {E H : Type*} [MeasurableSpace E] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (μ : Measure E)

/-- An ambient operator field with almost everywhere strong measurability on
vectors and a pointwise bound for trace pairings. -/
structure KPTraceField where
  S : E → H →L[ℂ] H
  c : E → ℝ
  measurable : ∀ z, AEStronglyMeasurable (fun x => S x z) μ
  bound : ∀ᵐ x ∂μ, HasTracePairingBound (S x) (c x)

namespace KPTraceField

/-- The two Hilbert–Schmidt factors may vary independently with the parameter. -/
def of_product {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {ι : Type*} (d : HilbertBasis ι ℂ F) (X Z : E → F →L[ℂ] H)
    (hx : ∀ᵐ x ∂μ, IsHilbertSchmidt (X x)) (hz : ∀ᵐ x ∂μ, IsHilbertSchmidt (Z x))
    (hm : ∀ y, AEStronglyMeasurable (fun x => X x ((Z x).adjoint y)) μ) :
    KPTraceField (H := H) μ where
  S x := X x ∘L (Z x).adjoint
  c x := hilbertSchmidtNormIn d (X x) * hilbertSchmidtNormIn d (Z x)
  measurable := hm
  bound := by
    filter_upwards [hx,hz] with x hX hZ
    exact HasTracePairingBound.of_hilbertSchmidt d _ _ hX hZ

variable {μ} (A : KPTraceField (H := H) μ)

/-- Weak measurability suffices for the multiplier on a separable block. -/
theorem measurable_trace (U : Submodule ℂ H) [CompleteSpace U] [TopologicalSpace.SeparableSpace U]
    (T : E → U →L[ℂ] U) (hT : ∀ y z, AEStronglyMeasurable (fun x => ⟪y,T x z⟫_ℂ) μ) :
    AEStronglyMeasurable (fun x => operatorTrace (T x ∘L orthogonalCompression U (A.S x))) μ := by
  obtain ⟨ι,d,_⟩ := exists_hilbertBasis ℂ U
  have : Countable ι := countable_of_hilbertBasis d
  let R := fun x => orthogonalCompression U (A.S x)
  have hr (z : U) : AEStronglyMeasurable (fun x => R x z) μ :=
    U.orthogonalProjectionOnto.continuous.comp_aestronglyMeasurable (A.measurable z)
  have h : AEStronglyMeasurable (fun x => ∑' j, ⟪d j,T x (R x (d j))⟫_ℂ) μ :=
    AEStronglyMeasurable.tsum fun j => KPTraceSummable.coefficient hT (hr (d j)) (d j)
  apply h.congr
  filter_upwards [A.bound] with x hx
  have hc := (operatorTrace_orthogonalCompression_add U _ hx.1).1
  exact (operatorTraceBasis U _ ι d (isTraceClass_postcomp _ (T x) hc)).2.symm

variable {J : Type*} (W : J → Submodule ℂ H) [∀ i, CompleteSpace (W i)]
  (ho : Pairwise fun i j => W i ⟂ W j) (B : ∀ i, E → W i →L[ℂ] W i)
  (b : E → ℝ) (hb : ∀ᵐ x ∂μ, 0 ≤ b x)
  (hB : ∀ i, ∀ᵐ x ∂μ, ‖B i x‖ ≤ b x)

include ho hb hB in
/-- Only a finite intersection of conull sets is needed for each partial sum. -/
theorem finite_bound (s : Finset J) :
    ∀ᵐ x ∂μ, ∑ i ∈ s, ‖operatorTrace (B i x ∘L orthogonalCompression (W i) (A.S x))‖ ≤
      b x * A.c x := by
  have hs : ∀ᵐ x ∂μ, ∀ i ∈ s, ‖B i x‖ ≤ b x :=
    (ae_ball_iff s.countable_toSet).mpr fun i _ => hB i
  filter_upwards [A.bound, hb, hs] with x hx h₁ h₂
  exact hx.sum_norm_compression_le W ho s (fun i => B i x) h₁ h₂

include ho hb hB in
/-- One integrable ambient bound controls all the integrals of absolute traces.
The family of subspaces need not be countable or exhaustive. -/
theorem traceSummable [∀ i, TopologicalSpace.SeparableSpace (W i)]
    (hm : ∀ i y z, AEStronglyMeasurable (fun x => ⟪y,B i x z⟫_ℂ) μ)
    {g : E → ℝ} (hi : Integrable g μ) (hg : ∀ᵐ x ∂μ, b x * A.c x ≤ g x) :
    KPTraceSummable (J := J) (E := fun _ => E) (H := fun i => W i) (fun _ => μ)
      (fun i x => B i x ∘L orthogonalCompression (W i) (A.S x)) := by
  let f := fun i x => operatorTrace (B i x ∘L orthogonalCompression (W i) (A.S x))
  have hf (i : J) : Integrable (f i) μ := by
    apply hi.mono' (A.measurable_trace _ (B i) (hm i))
    filter_upwards [A.finite_bound W ho B b hb hB {i},hg] with x hx hle
    simpa only [Finset.sum_singleton] using hx.trans hle
  refine ⟨fun i => ?_, hf, ?_⟩
  · filter_upwards [A.bound] with x hx
    exact isTraceClass_postcomp _ _ (operatorTrace_orthogonalCompression_add (W i) _ hx.1).1
  refine summable_of_sum_le (c := ∫ x, g x ∂μ)
    (fun i => integral_nonneg fun _ => norm_nonneg _) fun s => ?_
  have hfi (i : J) (_ : i ∈ s) : Integrable (fun x => ‖f i x‖) μ := (hf i).norm
  refine (integral_finsetSum s hfi).symm.trans_le ?_
  apply integral_mono_ae (integrable_finsetSum _ hfi) hi
  filter_upwards [A.finite_bound W ho B b hb hB s,hg] with x hx hle
  exact hx.trans hle

end KPTraceField
end Langlands.KazhdanPatterson
