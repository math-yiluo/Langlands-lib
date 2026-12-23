import Langlands.Endoscopy.Weighted.UnitBlocks
import Langlands.Endoscopy.Weighted.SegmentVolumeProof
import Langlands.Endoscopy.Weighted.CentralizerWeight

/-! # Two chamber heights at a transverse place -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open MeasureTheory GMFamily Classical Module Submodule ChamberWeight

universe u v w
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem projectedWeight_endpoints {V : Submodule ℝ E} (hv : V ≠ ⊥)
    {I : Type*} [Finite I] (Y : I → E) {x y : E} (hx : x ∈ V) {t : ℝ} (ht : 0 ≤ t)
    (he : Set.range Y = Set.range (ends (fun _ : Unit => y) x t)) :
    projectedWeight V Y = if finrank ℝ V = 1 then t * ‖x‖ else 0 := by
  rw [projectedWeight_congr_range he, oneSegment E V _ _ x t ht,
    projectedWeight_const hv, zero_add, V.starProjection_eq_self_iff.mpr hx]
  by_cases h0 : x = 0
  · simp [h0]
  have hle : ℝ ∙ x ≤ V := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)
  split_ifs with hd
  · have hs := Submodule.eq_of_le_of_finrank_le hle (by rw [hd, finrank_span_singleton h0])
    rw [hs, Submodule.inf_orthogonal_eq_bot, projectedWeight_bot, mul_one]
  · have hn : V ⊓ (ℝ ∙ x)ᗮ ≠ ⊥ := by
      intro hb
      have heq := Submodule.finrank_add_inf_finrank_orthogonal hle
      rw [inf_comm, hb, finrank_bot, add_zero, finrank_span_singleton h0] at heq
      exact hd heq.symm
    rw [projectedWeight_const hn, mul_zero]

namespace HeightBlock
variable {a : Submodule ℝ E} (B : HeightBlock.{u,v,w} a)

/-- On the support of each density the negative chamber heights are the
endpoints of one segment. Its length parameter may be zero. -/
def SegmentHeights (R : Finset E) (x : E) (t : ∀ c, B.X c → ℝ) : Prop :=
  ∀ c, ∀ᵐ u ∂B.ν c, B.f c u ≠ 0 → 0 ≤ t c u ∧ ∃ y,
    Set.range (fun P : parabolics R a => (↑(-B.H c u P.val) : E)) =
      Set.range (ends (fun _ : Unit => y) x (t c u))

/-- The integral of the scalar height parameter with the block densities. -/
def moment (t : ∀ c, B.X c → ℝ) : ℂ := ∑ c, ∫ u, (t c u : ℂ) * B.f c u ∂B.ν c

theorem value_of_segment {R : Finset E} (hv : relativeSpace R a ≠ ⊥)
    {x : E} (hx : x ∈ relativeSpace R a) {t : ∀ c, B.X c → ℝ} (h : B.SegmentHeights R x t) :
    B.value R = if finrank ℝ (relativeSpace R a) = 1 then B.moment t * ‖x‖ else 0 := by
  unfold value moment
  split_ifs with hd
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [h c] with u hu
    by_cases hf : B.f c u = 0
    · simp [hf]
    obtain ⟨ht, y, he⟩ := hu hf
    rw [hull, projectedWeight_endpoints hv _ hx ht he, ite_eq_left hd, Complex.ofReal_mul,
      mul_right_comm]
  · refine Finset.sum_eq_zero fun c _ => integral_eq_zero_of_ae ?_
    filter_upwards [h c] with u hu
    by_cases hf : B.f c u = 0
    · simp [hf]
    obtain ⟨ht, y, he⟩ := hu hf
    rw [hull, projectedWeight_endpoints hv _ hx ht he, ite_eq_right hd, Complex.ofReal_zero,
      zero_mul, Pi.zero_apply]

omit [FiniteDimensional ℝ E] in
/-- In the simple-pole case the parameter is a common degree on the
outer shell and zero on the integral part. -/
theorem moment_shell (s : ∀ c, Set (B.X c)) (hs : ∀ c, MeasurableSet (s c)) (d : ℝ) :
    B.moment (fun c u => if u ∈ s c then d else 0) =
      (d : ℂ) * ∑ c, ∫ u in s c, B.f c u ∂B.ν c := by
  rw [moment, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← integral_const_mul, ← integral_indicator (hs c)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u => by
    by_cases h : u ∈ s c <;> simp [h, Set.indicator])

end HeightBlock
end Langlands.Endoscopy.Weighted
