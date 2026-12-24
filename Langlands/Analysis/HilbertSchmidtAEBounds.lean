import Langlands.Analysis.HilbertSchmidtCountableBounds
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Hilbert–Schmidt operators from almost-everywhere bounds -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Filter Metric Set TopologicalSpace
open scoped Topology

namespace Langlands.Analysis.OperatorIdeals

universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {X : Type v} [MeasurableSpace X] {μ : Measure X}

/-- Every output admits an almost-everywhere bound from a fixed countable
family of square-integrable majorants. No continuity in the evaluation point
or common exceptional null set is required. -/
def HasCountableAEBounds (T : E →L[ℂ] Lp ℂ 2 μ) : Prop :=
  ∃ g : ℕ → X → ℝ, (∀ n, Integrable (fun x => g n x ^ 2) μ) ∧
    ∀ z : E, ∃ n, ∀ᵐ x ∂μ, ‖T z x‖ ≤ g n x

omit [CompleteSpace E] in
private theorem closed_ae_bound (T : E →L[ℂ] Lp ℂ 2 μ) (g : X → ℝ) :
    IsClosed {z | ∀ᵐ x ∂μ, ‖T z x‖ ≤ g x} := by
  apply isSeqClosed_iff_isClosed.mp
  intro z a hz h
  obtain ⟨k, _, hk⟩ := (tendstoInMeasure_of_tendsto_Lp
    (T.continuous.continuousAt.tendsto.comp h)).exists_seq_tendsto_ae
  have hbound : ∀ᵐ x ∂μ, ∀ n, ‖T (z (k n)) x‖ ≤ g x := ae_all_iff.mpr fun n => hz (k n)
  filter_upwards [hk, hbound] with x hx hb
  exact le_of_tendsto hx.norm (Eventually.of_forall hb)

/-- A single majorant suffices on some ball about the origin. -/
theorem HasCountableAEBounds.on_ball {T : E →L[ℂ] Lp ℂ 2 μ} (hT : HasCountableAEBounds T) :
    ∃ (r : ℝ) (g : X → ℝ), 0 < r ∧ Integrable (fun x => g x ^ 2) μ ∧
      ∀ z ∈ closedBall (0 : E) r, ∀ᵐ x ∂μ, ‖T z x‖ ≤ g x := by
  obtain ⟨g, hg, h⟩ := hT
  let S := fun n => {z | ∀ᵐ x ∂μ, ‖T z x‖ ≤ g n x}
  have hs : ∀ n, IsClosed (S n) := fun n => closed_ae_bound T (g n)
  have hu : ⋃ n, S n = univ := eq_univ_of_forall fun z => mem_iUnion.mpr (h z)
  obtain ⟨n, a, ha⟩ := nonempty_interior_of_iUnion_of_closed hs hu
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp ha)
  refine ⟨r, fun x => 2 * g n x, hr, ?_, ?_⟩
  · simp only [mul_pow]
    exact (hg n).const_mul _
  intro z hz
  have hza : z + a ∈ closedBall a r := by simpa [mem_closedBall] using hz
  have ha' : ∀ᵐ x ∂μ, ‖T a x‖ ≤ g n x := (show a ∈ S n from interior_subset ha)
  have hz' : ∀ᵐ x ∂μ, ‖T (z + a) x‖ ≤ g n x := hball hza
  rw [map_add] at hz'
  filter_upwards [ha', hz', Lp.coeFn_add (T z) (T a)] with x h₁ h₂ h₃
  rw [h₃, Pi.add_apply] at h₂
  rw [two_mul]
  simpa only [add_sub_cancel_right] using (norm_sub_le (T z x + T a x) (T a x)).trans
    (add_le_add h₂ h₁)

omit [CompleteSpace E] in
private theorem finite_evaluations (T : E →L[ℂ] Lp ℂ 2 μ) (V : Submodule ℂ E)
    [FiniteDimensional ℂ V] : ∃ k : X → V →L[ℂ] ℂ,
      ∀ z : V, (T z : X → ℂ) =ᵐ[μ] fun x => k x z := by
  let b := Module.finBasis ℂ V
  let k (x : X) := (b.constr ℂ (fun i => T (b i) x)).toContinuousLinearMap
  refine ⟨k, fun z => ?_⟩
  have he : T z = ∑ i, b.repr z i • T (b i) := by
    conv_lhs => rw [← b.sum_repr z]
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul]
  rw [he]
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  have hm : ∀ᵐ x ∂μ, ∀ i, (b.repr z i • T (b i) : Lp ℂ 2 μ) x = b.repr z i • T (b i) x :=
    ae_all_iff.mpr fun i => Lp.coeFn_smul _ _
  filter_upwards [hm] with x hx
  change (∑ i, (b.repr z i • T (b i) : Lp ℂ 2 μ) x) = b.constr ℂ (fun i => T (b i) x) z
  simp only [Module.Basis.constr_apply_fintype, hx, Module.Basis.equivFun_apply]

omit [CompleteSpace E] in
private theorem finite_opNorm_bound (T : E →L[ℂ] Lp ℂ 2 μ) {r : ℝ} (hr : 0 < r)
    (g : X → ℝ) (h : ∀ z ∈ closedBall (0 : E) r, ∀ᵐ x ∂μ, ‖T z x‖ ≤ g x)
    (V : Submodule ℂ E) [FiniteDimensional ℂ V] (k : X → V →L[ℂ] ℂ)
    (he : ∀ z : V, (T z : X → ℂ) =ᵐ[μ] fun x => k x z) :
    ∀ᵐ x ∂μ, ‖k x‖ ≤ g x / r := by
  let B := closedBall (0 : V) r
  let : Nonempty B := ⟨⟨0, mem_closedBall_self hr.le⟩⟩
  obtain ⟨z, hz⟩ := exists_dense_seq B
  have hb : ∀ᵐ x ∂μ, ∀ n, ‖k x (z n)‖ ≤ g x := by
    refine ae_all_iff.mpr fun n => ?_
    have hn : ((z n).val : E) ∈ closedBall (0 : E) r := by
      rw [mem_closedBall, dist_zero_right]
      exact mem_closedBall_zero_iff.mp (z n).property
    filter_upwards [he (z n), h _ hn] with x hx h₁
    exact hx ▸ h₁
  filter_upwards [hb] with x hx
  refine ContinuousLinearMap.opNorm_bound_of_ball_bound hr _ _ fun y hy => ?_
  have hc : IsClosed {w : B | ‖k x w‖ ≤ g x} :=
    isClosed_le ((k x).continuous.comp continuous_subtype_val).norm continuous_const
  have hi : Set.range z ⊆ {w : B | ‖k x w‖ ≤ g x} := by
    rintro _ ⟨n, rfl⟩
    exact hx n
  exact hc.closure_subset_iff.mpr hi (hz (⟨y, hy⟩ : B))

/-- A countable covering by square-integrable almost-everywhere bounds
forces square-summability on a Hilbert basis, even for nonseparable input. -/
theorem HasCountableAEBounds.isHilbertSchmidt {T : E →L[ℂ] Lp ℂ 2 μ}
    (hT : HasCountableAEBounds T) : IsHilbertSchmidt T := by
  classical
  obtain ⟨r, g, hr, hg, h⟩ := hT.on_ball
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ E
  let G := fun x => (g x / r) ^ 2
  have hG : Integrable G μ := by
    simp only [G, div_pow]
    exact hg.div_const _
  refine ⟨ι, b, summable_of_sum_le (fun _ => sq_nonneg _) (c := ∫ x, G x ∂μ) ?_⟩
  intro s
  let V := Submodule.span ℂ (b '' (s : Set ι))
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (s.finite_toSet.image b)
  obtain ⟨k, he⟩ := finite_evaluations T V
  let L := fun x => k x ∘L V.orthogonalProjectionOnto
  have hL : ∀ᵐ x ∂μ, ‖L x‖ ^ 2 ≤ G x := by
    filter_upwards [finite_opNorm_bound T hr g h V k he] with x hx
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) V.orthogonalProjectionOnto_norm_le)).trans hx
  have hrep (z : E) : ((T ∘L V.starProjection) z : X → ℂ) =ᵐ[μ] fun x => L x z :=
    he (V.orthogonalProjectionOnto z)
  obtain ⟨hs, hb⟩ := (hilbertSchmidtDominatedEvaluation.{u,v,u} E X μ
    (T ∘L V.starProjection) L G hG hrep hL).2 ι b
  refine le_trans (le_of_eq ?_) ((hs.sum_le_tsum s (fun _ _ => sq_nonneg _)).trans hb)
  refine Finset.sum_congr rfl fun i hi => ?_
  have hv : b i ∈ V := Submodule.subset_span (Set.mem_image_of_mem b hi)
  rw [ContinuousLinearMap.comp_apply, V.starProjection_eq_self_iff.mpr hv]

/-- Essential boundedness of every individual image suffices on a finite
measure space. The bound can depend on the input vector. -/
theorem isHilbertSchmidt_of_ae_bounded [IsFiniteMeasure μ] (T : E →L[ℂ] Lp ℂ 2 μ)
    (h : ∀ z : E, ∃ B : ℝ, ∀ᵐ x ∂μ, ‖T z x‖ ≤ B) : IsHilbertSchmidt T := by
  apply HasCountableAEBounds.isHilbertSchmidt
  refine ⟨fun n _ => (n : ℝ), fun _ => integrable_const _, fun z => ?_⟩
  obtain ⟨B, hb⟩ := h z
  obtain ⟨n, hn⟩ := exists_nat_ge B
  exact ⟨n, hb.mono fun _ h' => h'.trans hn⟩

end Langlands.Analysis.OperatorIdeals
