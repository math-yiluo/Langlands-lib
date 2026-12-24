import Langlands.Endoscopy.GeometricTransfer.ChamberBump

/-! # Common cutoffs from homogeneous invariant coordinates -/

noncomputable section
open Filter Set Metric
open scoped ContDiff Topology
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.RayJet
variable {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Dilation with the degrees of the coordinates of the invariant parameter. -/
def scale (w : ι → ℕ) (t : ℝ) (y : ι → F) : ι → F := fun i => t ^ w i • y i

variable {w : ι → ℕ}

theorem norm_scale_le (hw : ∀ i, 0 < w i) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (y : ι → F) : ‖scale w t y‖ ≤ t * ‖y‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [scale, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ t ^ w i)]
  exact mul_le_mul (pow_le_of_le_one ht ht' (hw i).ne') (norm_le_pi_norm y i)
    (norm_nonneg _) ht

omit [Fintype ι] in
theorem scale_inv {t : ℝ} (ht : t ≠ 0) (y : ι → F) : scale w t (scale w t⁻¹ y) = y := by
  ext i
  simp [scale, smul_smul, ht]

/-- A family of smooth homogeneous coordinates detecting the origin. -/
structure Coordinates (w : ι → ℕ) (q : E → ι → F) : Prop where
  smooth : ContDiff ℝ ∞ q
  zero : ∀ x, q x = 0 ↔ x = 0
  scales : ∀ t > 0, ∀ x, q (t • x) = scale w t (q x)

variable [FiniteDimensional ℝ F]

/-- Shrink all parameters by their respective weights before pulling back to a chart. -/
def weightedBump (w : ι → ℕ) (c t : ℝ) : (ι → F) → ℂ :=
  dilate (unitBump (ι → F)) c ∘ scale w t⁻¹

theorem weightedBump_smooth (w : ι → ℕ) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    ContDiff ℝ ∞ (weightedBump w c t : (ι → F) → ℂ) := by
  apply (shrinking_unitBump.smooth c hc).comp
  apply contDiff_pi.mpr
  exact fun i => contDiff_const.smul (contDiff_pi.mp contDiff_id i)

theorem weightedBump_off (hw : ∀ i, 0 < w i) {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    (ht' : t ≤ 1) (y : ι → F) (hy : t * c < ‖y‖) : weightedBump w c t y = 0 := by
  apply shrinking_unitBump.off c hc
  apply lt_of_mul_lt_mul_left _ ht.le
  have h := norm_scale_le hw ht.le ht' (scale w t⁻¹ y)
  rw [scale_inv ht.ne'] at h
  exact hy.trans_le h

namespace Coordinates
variable [FiniteDimensional ℝ E] {q : E → ι → F} (h : Coordinates w q)

omit [FiniteDimensional ℝ F] in
include h in
theorem lower (hw : ∀ i, 0 < w i) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ x : E, 1 ≤ ‖x‖ → c < ‖q x‖ := by
  have hs := ((isCompact_sphere (0 : E) 1).image h.smooth.continuous).isClosed
  have hz : (0 : ι → F) ∈ (q '' sphere 0 1)ᶜ := by
    rintro ⟨x, hx, he⟩
    rw [(h.zero _).mp he] at hx
    simp at hx
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hs.isOpen_compl.mem_nhds hz)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with c hc x hx
  have hxp : 0 < ‖x‖ := zero_lt_one.trans_le hx
  let a := ‖x‖⁻¹
  have ha : 0 < a := inv_pos.mpr hxp
  have ha' : a ≤ 1 := inv_le_one_of_one_le₀ hx
  have hx' : a • x ∈ sphere 0 1 := by
    rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg ha.le]
    exact inv_mul_cancel₀ hxp.ne'
  have hq : r ≤ ‖q (a • x)‖ := by
    by_contra! hlt
    exact hsub (show q (a • x) ∈ ball 0 r by simpa using hlt) ⟨_, hx', rfl⟩
  rw [h.scales a ha] at hq
  exact lt_of_lt_of_le hc (hq.trans ((norm_scale_le hw ha.le ha' _).trans
    (mul_le_of_le_one_left (norm_nonneg _) ha')))

include h in
theorem shrinking (hw : ∀ i, 0 < w i) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), Shrinking (fun t => weightedBump w c t ∘ q) id := by
  filter_upwards [self_mem_nhdsWithin, h.lower hw] with c hc hq
  change 0 < c at hc
  let b := dilate (unitBump (ι → F)) c
  have hoff : ∀ x, 1 ≤ ‖x‖ → (b ∘ q) x = 0 := fun x hx =>
    shrinking_unitBump.off c hc _ (hq x hx)
  have hs : HasCompactSupport (b ∘ q) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
    intro x hx
    rw [mem_closedBall, dist_zero_right]
    exact le_of_not_gt fun hlt => hx (hoff x hlt.le)
  have h0 : Tendsto q (𝓝 0) (𝓝 0) := by
    simpa only [(h.zero 0).mpr rfl] using h.smooth.continuous.tendsto 0
  have hb := shrinking_dilate ((shrinking_unitBump.smooth c hc).comp h.smooth) hs
    (h0.eventually (shrinking_unitBump.one c hc)) hoff
  have he : ∀ t > 0, weightedBump w c t ∘ q = dilate (b ∘ q) t := by
    intro t ht
    ext x
    change b (scale w t⁻¹ (q x)) = b (q (t⁻¹ • x))
    rw [h.scales _ (inv_pos.mpr ht)]
  refine ⟨fun t ht => he t ht ▸ hb.smooth t ht, ?_, ?_, ?_⟩
  · intro t ht
    rw [he t ht]
    exact hb.one t ht
  · intro t ht
    rw [he t ht]
    exact hb.off t ht
  · intro i
    obtain ⟨B, hB, hbound⟩ := hb.growth i
    refine ⟨B, hB, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hbound] with t ht hbt
    rw [he t ht]
    exact hbt

end Coordinates
end Langlands.Endoscopy.GeometricTransfer.RayJet
