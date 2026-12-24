import Langlands.Endoscopy.Weighted.RestrictedHeights
import Langlands.Endoscopy.Weighted.SegmentIntegrals

/-! # Restriction of Levi integrals for a single segment -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.ChamberRestriction
open MeasureTheory GMFamily Classical
universe u u' v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {E : Type u} {E' : Type u'} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E']
  {ι κ : Type*} [Fintype ι] [PartialOrder ι] [OrderBot ι] [OrderTop ι]
  [Fintype κ] [PartialOrder κ] [OrderBot κ] [OrderTop κ]
  {G : LeviSpaces ι E} {H : LeviSpaces κ E'}
  {T : LeviRootRow G ⊤} {U : LeviRootRow H ⊤}
  (C : ChamberRestriction T.R (G.flat ⊥) U.R (H.flat ⊥)) {d : ℝ}
  {B : LeviBlock.{u',v,w} U} {x : H.flat ⊥} {t : ∀ c, B.block.X c → ℝ}

/-- Projection transports the two scalar integrability conditions to the
new chamber data without a dimension assumption on the image. -/
theorem segmentData (hd : 0 ≤ d) (h : B.block.SegmentData U.R x.val t) :
    (C.block d B.block).SegmentData T.R (C.project x).val (fun c u => d * t c u) := by
  refine ⟨h.sfinite, ?_, C.segment T.root U.root U.levi hd B.admissible h.heights,
    h.density, ?_⟩
  · intro c u hf
    change IsPositiveOrthogonalSet T.R (G.flat ⊥) (-(C.heights d (B.block.H c u)))
    rw [C.neg_heights]
    exact C.positive U.root U.levi (h.positive c u hf) hd
  · intro c
    change Integrable (fun u => ((d * t c u : ℝ) : ℂ) * B.block.f c u) (B.block.ν c)
    simp only [Complex.ofReal_mul, mul_assoc]
    exact (h.first c).const_mul _

/-- The block of global Levi values computed with the local measures. -/
def segmentBlock (hd : 0 ≤ d) (h : B.block.SegmentData U.R x.val t) :
    LeviBlock.{u,v,w} T :=
  (C.segmentData hd h).toLeviBlock

theorem segmentBlock_segment (hd : 0 ≤ d) (h : B.block.SegmentData U.R x.val t) :
    (C.segmentBlock hd h).Segment (C.project x).val B.block.mass
      ((d : ℂ) * B.block.moment t * ‖(C.project x).val‖) := by
  refine ⟨rfl, fun c u => d * t c u, (C.segmentData hd h).heights, ?_⟩
  exact congrArg (· * (‖(C.project x).val‖ : ℂ)) (C.block_moment (d := d) (B := B.block) t)

theorem segmentBlock_value (hd : 0 ≤ d) (h : B.block.SegmentData U.R x.val t) (N : ι) :
    (C.segmentBlock hd h).value N = G.transverseValue N ((C.project x).val ∈ G.relative N)
      B.block.mass ((d : ℂ) * B.block.moment t * ‖(C.project x).val‖) :=
  (C.segmentBlock hd h).value_of_segment (C.segmentBlock_segment hd h) N

/-- Given a local value including the local direction length, remove that
length and insert the projected length and the residue degree. -/
theorem exists_segment (hd : 0 ≤ d) {m z : ℂ} (h : B.Segment x.val m z) (hx : x.val ≠ 0)
    {L : κ} (hl : Module.finrank ℝ (H.relative L) = 1) (hr : x.val ∈ H.relative L) :
    ∃ A : LeviBlock.{u,v,w} T, A.block = C.block d B.block ∧
      A.Segment (C.project x).val m ((d : ℂ) * (z / ‖x.val‖) * ‖(C.project x).val‖) := by
  obtain ⟨rfl, t, ht, rfl⟩ := h
  have hs := B.segmentData ht hx hl hr
  refine ⟨C.segmentBlock hd hs, rfl, ?_⟩
  rw [mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx))]
  exact C.segmentBlock_segment hd hs

theorem exists_constant (hd : 0 ≤ d) {m : ℂ} (h : B.ConstantOfMass m) :
    ∃ A : LeviBlock.{u,v,w} T, A.block = C.block d B.block ∧ A.ConstantOfMass m := by
  refine ⟨C.segmentBlock (x := 0) hd (B.constantData h.1), rfl, ?_⟩
  exact ⟨C.constant h.1, h.2⟩

end Langlands.Endoscopy.Weighted.ChamberRestriction
