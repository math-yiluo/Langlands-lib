import Langlands.Stabilization.Local.WeightedReal.WeightedBlockTrace
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # Uniform estimates for sums of weighted traces -/

noncomputable section

open scoped Topology NNReal

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

section Block

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

private theorem block_norm (W U : V →L[ℂ] V) :
    ‖weightedBlock W U‖ ≤ (Module.finrank ℂ V : ℝ) * (‖W‖ * ‖U‖) := by
  let b := stdOrthonormalBasis ℂ V
  unfold weightedBlock
  rw [LinearMap.trace_eq_sum_inner _ b]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin (Module.finrank ℂ V), ‖W‖ * ‖U‖ := by
      refine Finset.sum_le_sum fun j _ => ?_
      change ‖inner ℂ (b j) ((W.comp U) (b j))‖ ≤ _
      refine (norm_inner_le_norm _ _).trans ?_
      rw [b.orthonormal.norm_eq_one, one_mul]
      exact ((W.comp U).le_opNorm _).trans (by
        rw [b.orthonormal.norm_eq_one, mul_one]
        exact W.opNorm_comp_le U)
    _ = _ := by simp

private theorem continuous_block {A : Type*} [TopologicalSpace A]
    {W U : A → (V →L[ℂ] V)} (hW : Continuous W) (hU : Continuous U) :
    Continuous (fun v => weightedBlock (W v) (U v)) := by
  simp_rw [weightedBlock, LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℂ V)]
  refine continuous_finsetSum _ fun j _ => ?_
  exact continuous_const.inner (hW.clm_apply (hU.clm_apply continuous_const))

private def blockLinear {T : Type*} [AddCommGroup T] [Module ℂ T]
    (W : V →L[ℂ] V) (U : T →ₗ[ℂ] (V →L[ℂ] V)) : T →ₗ[ℂ] ℂ where
  toFun f := weightedBlock W (U f)
  map_add' f g := by
    unfold weightedBlock
    rw [map_add, ← map_add (LinearMap.trace ℂ V)]
    apply congrArg (LinearMap.trace ℂ V)
    ext x
    simp
  map_smul' c f := by
    unfold weightedBlock
    rw [map_smul, RingHom.id_apply, ← map_smul (LinearMap.trace ℂ V)]
    apply congrArg (LinearMap.trace ℂ V)
    ext x
    simp

private theorem block_decay (p D N : ℕ) {a b C x : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hC : 0 ≤ C) (W U : V →L[ℂ] V)
    (hW : (Module.finrank ℂ V : ℝ) ≤ C * (a * b) ^ D ∧ ‖W‖ ≤ C * (a * b) ^ D)
    (hU : ‖U‖ * (a * b) ^ (D + D + (N + p)) ≤ x) :
    ‖weightedBlock W U‖ * a ^ N ≤ (b ^ p)⁻¹ * C ^ 2 * x := by
  have ha' : 0 ≤ a := zero_le_one.trans ha
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hab : a ^ N * b ^ p ≤ (a * b) ^ (N + p) := by
    rw [pow_add, mul_pow, mul_pow]
    exact mul_le_mul (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hb))
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ ha)) (by positivity) (by positivity)
  rw [mul_assoc (b ^ p)⁻¹, ← div_eq_inv_mul, le_div_iff₀ (by positivity : 0 < b ^ p), mul_assoc]
  calc
    _ ≤ (C * (a * b) ^ D * (C * (a * b) ^ D * ‖U‖)) * (a * b) ^ (N + p) := by
      apply mul_le_mul _ hab (by positivity) (by positivity)
      exact (block_norm W U).trans (mul_le_mul hW.1 (mul_le_mul_of_nonneg_right hW.2
        (norm_nonneg _)) (by positivity) (by positivity))
    _ = C ^ 2 * (‖U‖ * (a * b) ^ (D + D + (N + p))) := by
      simp only [pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hU (sq_nonneg C)

end Block

private theorem continuous_linear_of_bound {T : Type*} [AddCommGroup T] [Module ℂ T]
    [TopologicalSpace T] [IsTopologicalAddGroup T] (l : T →ₗ[ℂ] ℂ) (q : Seminorm ℂ T)
    (hq : Continuous q) (hb : ∀ f, ‖l f‖ ≤ q f) : Continuous l := by
  apply continuous_of_continuousAt_zero l
  rw [ContinuousAt, map_zero]
  apply squeeze_zero_norm hb
  simpa using hq.tendsto 0

/-- Sum a family of compact type traces with polynomially bounded weights. -/
theorem weightedBlockTrace
    (T : Type*) [AddCommGroup T] [Module ℂ T] [TopologicalSpace T] [IsTopologicalAddGroup T]
    (A : Type*) [SeminormedAddCommGroup A] (ι κ : Type*) (V : ι → κ → Type*)
    [∀ i k, NormedAddCommGroup (V i k)] [∀ i k, InnerProductSpace ℂ (V i k)]
    [∀ i k, FiniteDimensional ℂ (V i k)] : WeightedBlockTraceStatement T A ι κ V := by
  intro r w p D C W U hr hw hs hC hW hU hpoly hrapid
  let z (i : ι) (k : κ) (v : A) := blockLinear (W i k v) (U i k v)
  let d (k : κ) := (w k ^ p)⁻¹ * C ^ 2
  have hd : Summable d := hs.mul_right _
  have hd0 (k : κ) : 0 ≤ d k := by
    have : 0 ≤ w k := zero_le_one.trans (hw k)
    unfold d
    positivity
  have bound (N : ℕ) : ∃ α : Seminorm ℂ T, Continuous α ∧
      ∀ i k v f, ‖z i k v f‖ * (r i * (1 + ‖v‖)) ^ N ≤ d k * α f := by
    obtain ⟨α, hα, h⟩ := hrapid (D + D + (N + p))
    refine ⟨α, hα, fun i k v f => ?_⟩
    exact block_decay p D N (one_le_mul_of_one_le_of_one_le (hr i)
      (le_add_of_nonneg_right (norm_nonneg v))) (hw k) hC _ _ (hpoly i k v) (h i k v f)
  obtain ⟨q, -, hq⟩ := bound 0
  simp only [pow_zero, mul_one] at hq
  have summ (i : ι) (v : A) (f : T) : Summable (fun k => z i k v f) :=
    Summable.of_norm_bounded (hd.mul_right (q f)) (fun k => hq i k v f)
  let B (i : ι) (v : A) : T →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∑' k, z i k v f
      map_add' := by
        intro f g
        simp only [map_add, (summ i v f).tsum_add (summ i v g)]
      map_smul' := by
        intro c f
        simp only [map_smul, RingHom.id_apply, smul_eq_mul, tsum_mul_left] }
  have total (N : ℕ) : ∃ β : Seminorm ℂ T, Continuous β ∧ ∀ i v f,
      Summable (fun k => ‖z i k v f‖) ∧
      (∑' k, ‖z i k v f‖) * r i ^ N * (1 + ‖v‖) ^ N ≤ β f ∧
      ‖B i v f‖ * r i ^ N * (1 + ‖v‖) ^ N ≤ β f := by
    obtain ⟨α, hα, h⟩ := bound N
    let c : ℝ≥0 := ⟨∑' k, d k, tsum_nonneg hd0⟩
    refine ⟨c • α, ?_, fun i v f => ?_⟩
    · exact continuous_const.mul hα
    have hs' := (summ i v f).norm
    have h' := (hs'.mul_right ((r i * (1 + ‖v‖)) ^ N)).tsum_le_tsum
      (fun k => h i k v f) (hd.mul_right (α f))
    rw [tsum_mul_right, tsum_mul_right, mul_pow, ← mul_assoc] at h'
    refine ⟨hs', h', le_trans ?_ h'⟩
    have : 0 ≤ r i := zero_le_one.trans (hr i)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hs') (by positivity)) (by positivity)
  obtain ⟨β, hβ, hb⟩ := total 0
  have hc (i : ι) (v : A) : Continuous (B i v) := by
    apply continuous_linear_of_bound _ β hβ
    intro f
    simpa only [pow_zero, mul_one] using (hb i v f).2.2
  refine ⟨fun i v => ⟨B i v, hc i v⟩, fun i v f => (summ i v f).hasSum, ?_, ?_, total⟩
  · intro i f
    exact continuous_tsum (f := fun k v => z i k v f)
      (fun k => continuous_block (hW i k) (hU i k f))
      (hd.mul_right (q f)) (fun k v => hq i k v f)
  · intro i v f s h
    apply tsum_eq_sum
    intro k hk
    change weightedBlock (W i k v) (U i k v f) = 0
    rw [h k hk]
    simp [weightedBlock]

end Langlands.Stabilization.Local.WeightedReal
