import Langlands.Endoscopy.Weighted.SegmentFaces

/-! # Building a Levi block from a segment and its first moment -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open MeasureTheory GMFamily Classical ChamberWeight Filter
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] [PartialOrder ι] [OrderBot ι] [OrderTop ι]
  {G : LeviSpaces ι E} {T : LeviRootRow G ⊤}

namespace HeightBlock
variable {R : Finset E} {a : Submodule ℝ E} {B : HeightBlock.{u,v,w} a} {x : E}
  {t : ∀ c, B.X c → ℝ}

/-- The two scalar integrability conditions that suffice for all face
integrals of a positive family of segments. -/
structure SegmentData (R : Finset E) (B : HeightBlock.{u,v,w} a)
    (x : E) (t : ∀ c, B.X c → ℝ) : Prop where
  sfinite (c : B.C) : SFinite (B.ν c)
  positive (c : B.C) (u : B.X c) : B.f c u ≠ 0 → IsPositiveOrthogonalSet R a (-(B.H c u))
  heights : B.SegmentHeights R x t
  density (c : B.C) : Integrable (B.f c) (B.ν c)
  first (c : B.C) : Integrable (fun u => (t c u : ℂ) * B.f c u) (B.ν c)

theorem ConstantHeights.segment (hr : IsRootSet R) (h : B.ConstantHeights R) :
    B.SegmentHeights R (0 : E) (fun _ _ => 0) := by
  obtain ⟨P, hp, _⟩ := exists_parabolic_posSet_subset hr (a.zero_mem)
  intro c
  filter_upwards [h c] with u hu
  intro hf
  obtain ⟨y, hy⟩ := hu hf
  refine ⟨le_rfl, (↑(-y) : E), Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨Q, rfl⟩
    exact ⟨((), false), by simp [ends, hy _ Q.property]⟩
  rintro _ ⟨⟨_, i⟩, rfl⟩
  exact ⟨⟨P, hp⟩, by simp [ends, hy _ hp]⟩

variable {B : HeightBlock.{u,v,w} (G.flat ⊥)} {t : ∀ c, B.X c → ℝ}

/-- Every integrand on a face agrees almost everywhere with one of three
functions, determined by the Levi alone. -/
theorem SegmentHeights.faceTerm_eq (h : B.SegmentHeights T.R x t)
    (hp : ∀ c u, B.f c u ≠ 0 → IsPositiveOrthogonalSet T.R (G.flat ⊥) (-(B.H c u)))
    {Q : Finset E} (hq : Q ∈ faces T.R (G.flat ⊥)) {N : ι}
    (he : faceSpace T.R (G.flat ⊥) Q = G.flat N) (c : B.C) :
    B.faceTerm T.R (G.flat N) Q c =ᵐ[B.ν c]
      if N = ⊥ then B.f c else
      if Module.finrank ℝ (G.relative N) = 1 ∧ x ∈ G.relative N then
        (fun u => (t c u : ℂ) * B.f c u * ‖x‖) else 0 := by
  by_cases hn : N = ⊥
  · rw [ite_eq_left hn, hn]
    exact Eventually.of_forall fun u => by
      simp only [faceTerm, leviFaceWeight_self T.root hq, Complex.ofReal_one, one_mul]
  rw [ite_eq_right hn]
  have hv := mt G.eq_bot_of_relative_eq_bot hn
  filter_upwards [h c] with u hu
  by_cases hf : B.f c u = 0
  · split <;> simp [faceTerm, hf]
  obtain ⟨ht, y, hy⟩ := hu hf
  rw [faceTerm, leviFaceWeight_segment T.root T.levi (hp c u hf) hq he hv ht hy]
  unfold LeviSpaces.relative
  split_ifs <;> simp only [Complex.ofReal_mul, mul_right_comm (t c u : ℂ),
    Complex.ofReal_zero, zero_mul, Pi.zero_apply]

theorem SegmentData.admissible (h : B.SegmentData T.R x t) : B.Admissible T.R := by
  refine ⟨h.sfinite, h.positive, fun Q hq c => ?_⟩
  have hm : faceSpace T.R (G.flat ⊥) Q ∈ leviSpaces T.R (G.flat ⊥) :=
    Finset.mem_image.mpr ⟨Q, hq, rfl⟩
  rw [T.interval] at hm
  obtain ⟨N, _, he⟩ := Finset.mem_image.mp hm
  rw [← he]
  apply Integrable.congr _ (h.heights.faceTerm_eq h.positive hq he.symm c).symm
  split_ifs
  · exact h.density c
  · exact (h.first c).mul_const _
  · exact integrable_zero _ _ _

/-- Realize the Levi values by face integrals, with independence from
the chosen face proved using the endpoint formula. -/
def SegmentData.toLeviBlock (h : B.SegmentData T.R x t) : LeviBlock.{u,v,w} T where
  block := B
  value N := B.faceValue T.R (G.flat N) (LeviBlock.exists_face T N).choose
  admissible := h.admissible
  descends N _ Q hq he := by
    unfold faceValue
    refine Finset.sum_congr rfl fun c _ => integral_congr_ae ?_
    have hs := (LeviBlock.exists_face T N).choose_spec
    exact (h.heights.faceTerm_eq h.positive hq he c).trans
      (h.heights.faceTerm_eq h.positive hs.1 hs.2 c).symm

end HeightBlock

namespace LeviBlock
variable (B : LeviBlock.{u,v,w} T) {x : E} {t : ∀ c, B.block.X c → ℝ}

/-- For a nonzero local direction on a relative line, integrability of
that face gives integrability of the scalar first moment. -/
theorem segmentData (h : B.block.SegmentHeights T.R x t) (hx : x ≠ 0)
    {N : ι} (hd : Module.finrank ℝ (G.relative N) = 1) (hr : x ∈ G.relative N) :
    B.block.SegmentData T.R x t := by
  refine ⟨B.admissible.sfinite, B.admissible.positive, h, B.integrable_density, fun c => ?_⟩
  obtain ⟨Q, hq, he⟩ := exists_face T N
  have hi := B.admissible.integrable Q hq c
  rw [he] at hi
  have hn : N ≠ ⊥ := by
    intro hbot
    rw [hbot, G.relative_bot, finrank_bot] at hd
    exact zero_ne_one hd
  have hf := hi.congr (h.faceTerm_eq B.admissible.positive hq he c)
  rw [ite_eq_right hn, ite_eq_left ⟨hd, hr⟩] at hf
  exact (integrable_mul_const_iff (isUnit_iff_ne_zero.mpr
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx))) _).mp hf

theorem constantData (h : B.block.ConstantHeights T.R) :
    B.block.SegmentData T.R (0 : E) (fun _ _ => 0) := by
  refine ⟨B.admissible.sfinite, B.admissible.positive, h.segment T.root, B.integrable_density, ?_⟩
  intro c
  simp

end LeviBlock
end Langlands.Endoscopy.Weighted
