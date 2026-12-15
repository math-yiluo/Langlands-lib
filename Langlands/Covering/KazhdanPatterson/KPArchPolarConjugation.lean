import Langlands.Covering.KazhdanPatterson.KPArchPolarLift

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Classical Matrix.Norms.Operator
open Real Set
namespace Langlands.KazhdanPatterson.KPArchRadial
local notation "G" => (Matrix (Fin 2) (Fin 2) ℝ)ˣ
local notation "M" => Matrix (Fin 2) (Fin 2) ℝ

/-- Segment from the identity to a matrix in the ambient vector space. -/
def segmentMatrix (g : G) (t : ℝ) : M := (1 - t) • (1 : M) + t • g.val

theorem realTrace_eq (g : G) : realTrace g = (radius g)⁻¹ * g.val.trace := by
  change (project g).val 0 0 + (project g).val 1 1 = _
  simp [project_val, Matrix.trace, Fin.sum_univ_two, mul_add]

theorem realTrace_conj (a g : G) : realTrace (a * g * a⁻¹) = realTrace g := by
  have h : radius (a * g * a⁻¹) = radius g := by
    rw [radius_mul, radius_mul, mul_right_comm, ← radius_mul, mul_inv_cancel, radius_one, one_mul]
  rw [realTrace_eq, realTrace_eq, h, Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

theorem det_conj (a g : G) : (a * g * a⁻¹).val.det = g.val.det := by
  rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
    ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one, one_mul]

theorem radius_sq_pos_det {g : G} (hd : 0 < g.val.det) : radius g ^ 2 = g.val.det := by
  rw [radius, Real.norm_eq_abs, abs_of_pos hd, Real.sq_sqrt hd.le]

theorem trace_bound_iff (g : G) : -2 < realTrace g ↔ 0 < g.val.trace + 2 * radius g := by
  rw [realTrace_eq, ← div_eq_inv_mul, lt_div_iff₀ (radius_pos g)]
  constructor <;> intro <;> linarith

theorem mem_polarDomain_of_trace {g : G} (hd : 0 < g.val.det) (ht : -2 < realTrace g) :
    g ∈ polarDomain := by
  refine ⟨hd, ?_⟩
  unfold lengthParam
  linarith [gap_nonneg ((2 : ℝ)⁻¹ * distanceParam g)]

theorem segmentMatrix_det (g : G) (t : ℝ) : (segmentMatrix g t).det =
    (1 - t) ^ 2 + t * (1 - t) * g.val.trace + t ^ 2 * g.val.det := by
  simp [segmentMatrix, Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two]
  ring

theorem segmentMatrix_trace (g : G) (t : ℝ) : (segmentMatrix g t).trace =
    2 * (1 - t) + t * g.val.trace := by
  simp [segmentMatrix, Matrix.trace, Fin.sum_univ_two]
  ring

theorem segmentMatrix_det_pos {g : G} (hd : 0 < g.val.det) (ht : -2 < realTrace g)
    (t : unitInterval) : 0 < (segmentMatrix g t).det := by
  rw [segmentMatrix_det, ← radius_sq_pos_det hd]
  rcases t.2.1.eq_or_lt with h | h
  · rw [← h]; norm_num
  rcases t.2.2.eq_or_lt with h' | h'
  · rw [h']; simpa using pow_pos (radius_pos g) 2
  have hp := mul_pos (mul_pos h (sub_pos.mpr h')) ((trace_bound_iff g).mp ht)
  linarith [sq_nonneg (1 - (t : ℝ) - t * radius g)]

/-- Straight path in the group when the determinant is positive and normalized trace exceeds −2. -/
def polarPath {g : G} (hd : 0 < g.val.det) (ht : -2 < realTrace g) (t : unitInterval) : G :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero _ (segmentMatrix_det_pos hd ht t).ne'

variable {g : G} (hd : 0 < g.val.det) (ht : -2 < realTrace g)

theorem polarPath_val (t : unitInterval) : (polarPath hd ht t).val = segmentMatrix g t := rfl

theorem polarPath_zero : polarPath hd ht 0 = 1 := by
  apply Units.ext
  simp [polarPath_val, segmentMatrix]

theorem polarPath_one : polarPath hd ht 1 = g := by
  apply Units.ext
  simp [polarPath_val, segmentMatrix]

theorem continuous_polarPath : Continuous (polarPath hd ht) := by
  apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.2
  change Continuous (fun t : unitInterval => segmentMatrix g t)
  unfold segmentMatrix
  fun_prop

theorem polarPath_trace (t : unitInterval) : -2 < realTrace (polarPath hd ht t) := by
  rw [trace_bound_iff, polarPath_val, segmentMatrix_trace]
  have hs := radius_sq_pos_det (g := polarPath hd ht t) (segmentMatrix_det_pos hd ht t)
  rw [polarPath_val, segmentMatrix_det, ← radius_sq_pos_det hd] at hs
  have h₁ := mul_nonneg (mul_nonneg t.2.1 (sub_nonneg.mpr t.2.2)) ((trace_bound_iff g).mp ht).le
  have hb : t * radius g - (1 - (t : ℝ)) ≤ radius (polarPath hd ht t) := by
    apply le_of_sq_le_sq _ (radius_pos _).le
    linarith
  rcases t.2.1.eq_or_lt with h | h
  · rw [← h]; nlinarith [radius_pos (polarPath hd ht t)]
  linarith [mul_pos h ((trace_bound_iff g).mp ht)]

include hd in
theorem realTrace_sq : realTrace (g ^ 2) = realTrace g ^ 2 - 2 := by
  have h := det_project_pos hd
  rw [Matrix.det_fin_two] at h
  change (project (g ^ 2)).val 0 0 + (project (g ^ 2)).val 1 1 =
    ((project g).val 0 0 + (project g).val 1 1) ^ 2 - 2
  simp only [map_mul, sq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination -2 * h

include hd in
theorem sq_mem_polarDomain (ht' : realTrace g ≠ 0) : g ^ 2 ∈ polarDomain := by
  apply mem_polarDomain_of_trace
  · rw [sq, Units.val_mul, Matrix.det_mul]
    exact mul_pos hd hd
  rw [realTrace_sq hd]
  linarith [sq_pos_of_ne_zero ht']

namespace PolarSection
variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {p : E →* G}
  (σ : PolarSection p) (hp : IsCoveringMap p)

include hd ht hp in
theorem lift_conj (a : E) : σ.lift (p a * g * (p a)⁻¹) = a * σ.lift g * a⁻¹ := by
  let γ := polarPath hd ht
  have hc : Continuous γ := continuous_polarPath hd ht
  have hm (t : unitInterval) : γ t ∈ polarDomain :=
    mem_polarDomain_of_trace (segmentMatrix_det_pos hd ht t) (polarPath_trace hd ht t)
  have hm' (t : unitInterval) : p a * γ t * (p a)⁻¹ ∈ polarDomain := by
    apply mem_polarDomain_of_trace
    · rw [det_conj]; exact (hm t).1
    rw [realTrace_conj]; exact polarPath_trace hd ht t
  have h : (fun t => σ.lift (p a * γ t * (p a)⁻¹)) = fun t => a * σ.lift (γ t) * a⁻¹ := by
    refine hp.eq_of_comp_eq ?_ ?_ ?_ 0 ?_
    · exact σ.cont.comp_continuous (by fun_prop) hm'
    · exact (continuous_const.mul (σ.cont.comp_continuous hc hm)).mul continuous_const
    · funext t
      simp only [Function.comp_apply, map_mul, map_inv, σ.proj _ (hm' t), σ.proj _ (hm t)]
    · simp [γ, polarPath_zero, σ.one]
  simpa only [γ, polarPath_one] using congrFun h 1

include hd hp in
theorem lift_sq (ht' : 0 < realTrace g) : σ.lift (g ^ 2) = (σ.lift g) ^ 2 := by
  have ht : -2 < realTrace g := by linarith
  let γ := polarPath hd ht
  have hc : Continuous γ := continuous_polarPath hd ht
  have hm (t : unitInterval) : γ t ∈ polarDomain :=
    mem_polarDomain_of_trace (segmentMatrix_det_pos hd ht t) (polarPath_trace hd ht t)
  have hm' (t : unitInterval) : γ t ^ 2 ∈ polarDomain := by
    apply sq_mem_polarDomain (hm t).1
    apply ne_of_gt
    rw [realTrace_eq, show (γ t).val = segmentMatrix g t from rfl, segmentMatrix_trace]
    have ht0 : 0 < g.val.trace := by
      rw [realTrace_eq] at ht'
      exact pos_of_mul_pos_right ht' (inv_pos.mpr (radius_pos _)).le
    apply mul_pos (inv_pos.mpr (radius_pos _))
    rcases t.2.1.eq_or_lt with h | h
    · rw [← h]; norm_num
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (sub_nonneg.mpr t.2.2)) (mul_pos h ht0)
  have h : (fun t => σ.lift (γ t ^ 2)) = fun t => (σ.lift (γ t)) ^ 2 := by
    refine hp.eq_of_comp_eq ?_ ?_ ?_ 0 ?_
    · exact σ.cont.comp_continuous (hc.pow 2) hm'
    · exact (σ.cont.comp_continuous hc hm).pow 2
    · funext t
      simp only [Function.comp_apply, map_pow, σ.proj _ (hm' t), σ.proj _ (hm t)]
    · simp [γ, polarPath_zero, σ.one]
  simpa only [γ, polarPath_one] using congrFun h 1

end PolarSection
end Langlands.KazhdanPatterson.KPArchRadial
