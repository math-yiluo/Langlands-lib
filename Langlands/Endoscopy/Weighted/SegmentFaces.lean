import Langlands.Endoscopy.Weighted.AuxiliaryTransverse
import Langlands.Endoscopy.Weighted.TransverseHeights
import Langlands.Endoscopy.Weighted.WeightProjectionProof

/-! # All Levi face integrals of a block with two endpoint heights -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open MeasureTheory GMFamily Classical ChamberWeight
open scoped RealInnerProductSpace
universe u v w
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R Q : Finset E} {a L : Submodule ℝ E}

/-- A positive orthogonal set taking the two endpoint values has either
both values on a given face or just one. The first case applies when
the segment direction is in the relative space of the face. -/
theorem leviFaceWeight_segment (hr : IsRootSet R) (ha : IsLeviSpace R a)
    {Y : Finset E → a} (hy : IsPositiveOrthogonalSet R a Y)
    (hQ : Q ∈ faces R a) (hl : faceSpace R a Q = L) (hn : a ⊓ Lᗮ ≠ ⊥)
    {x y : E} {t : ℝ} (ht : 0 ≤ t)
    (he : Set.range (fun P : parabolics R a => (Y P.val : E)) =
      Set.range (ends (fun _ : Unit => y) x t)) :
    leviFaceWeight R a L Y Q =
      if Module.finrank ℝ (a ⊓ Lᗮ : Submodule ℝ E) = 1 ∧ x ∈ a ⊓ Lᗮ then t * ‖x‖ else 0 := by
  obtain ⟨q, hq, rfl⟩ := mem_faces_iff.mp hQ
  let I := {S : parabolics R a // posSet R q ⊆ S.val}
  let f (P : I) : E := Y P.val.val
  have hs (P : parabolics R a) : ∃ c : ℝ, (Y P.val : E) = y + c • x := by
    have hp : (Y P.val : E) ∈ Set.range (ends (fun _ : Unit => y) x t) :=
      he ▸ Set.mem_range_self P
    obtain ⟨⟨_, b⟩, hb⟩ := hp
    cases b
    · exact ⟨0, by simpa [ends] using hb.symm⟩
    · exact ⟨t, hb.symm⟩
  have hd (P S : parabolics R a) : ∃ c : ℝ, (Y P.val : E) - Y S.val = c • x := by
    obtain ⟨b, hb⟩ := hs P
    obtain ⟨c, hc⟩ := hs S
    exact ⟨b - c, by rw [hb, hc, add_sub_add_left_eq_sub, sub_smul]⟩
  change projectedWeight (a ⊓ Lᗮ) f = _
  by_cases hx : x ∈ a ⊓ Lᗮ
  · have hqL : q ∈ L := hl ▸ (mem_faceSpace_posSet_iff hr).mpr ⟨hq, fun _ _ h => h⟩
    have heq : Set.range f = Set.range (ends (fun _ : Unit => y) x t) := by
      rw [← he]
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨P, rfl⟩
        exact ⟨P.val, rfl⟩
      rintro _ ⟨P, rfl⟩
      have hm (S : Finset E) (hS : S ∈ parabolics R a) : ⟪q, (Y S : E)⟫ ≤ ⟪q, (Y P.val : E)⟫ := by
        obtain ⟨c, hc⟩ := hd ⟨S, hS⟩ P
        have hv : (Y S : E) - Y P.val ∈ Lᗮ := hc.symm ▸ (Lᗮ).smul_mem c hx.2
        rw [Submodule.mem_orthogonal] at hv
        have hz := hv q hqL
        rw [inner_sub_right, sub_eq_zero] at hz
        exact hz.le
      obtain ⟨S, hS, hqS, hY⟩ :=
        WeightProjection.exists_chamber_eq_of_isMax hr ha hy hq P.property hm
      exact ⟨⟨⟨S, hS⟩, hqS⟩, congrArg Subtype.val hY⟩
    rw [projectedWeight_endpoints hn f hx ht heq]
    simp only [and_iff_left hx]
  · obtain ⟨P, hP, hp⟩ := exists_parabolic_posSet_subset hr hq
    let P₀ : I := ⟨⟨P, hP⟩, hp⟩
    have : Nonempty I := ⟨P₀⟩
    have heq : f = fun _ => f P₀ := by
      funext S
      obtain ⟨c, hc⟩ := hd S.val P₀.val
      have hv := WeightProjection.sub_mem_faceOrthogonal hr ha hy hq
        S.val.property P₀.val.property S.property P₀.property
      rw [hl, hc] at hv
      have hz : c = 0 := by
        by_contra hc'
        exact hx ((Submodule.smul_mem_iff _ hc').mp hv)
      rw [hz, zero_smul, sub_eq_zero] at hc
      exact hc
    rw [heq, projectedWeight_const hn, ite_eq_right (fun h => hx h.2)]

namespace LeviBlock
variable {ι : Type*} [Fintype ι] [PartialOrder ι] [OrderBot ι] [OrderTop ι]
  {G : LeviSpaces ι E} {T : LeviRootRow G ⊤} (B : LeviBlock.{u,v,w} T)

/-- A single height calculation on the full set of chambers. The scalar
`z` includes both the first moment and the length of the direction. -/
def Segment (x : E) (m z : ℂ) : Prop :=
  B.block.mass = m ∧ ∃ t, B.block.SegmentHeights T.R x t ∧ B.block.moment t * ‖x‖ = z

theorem value_of_segment {x : E} {m z : ℂ} (hs : B.Segment x m z) (N : ι) :
    B.value N = G.transverseValue N (x ∈ G.relative N) m z := by
  rw [LeviSpaces.transverseValue]
  by_cases hn : N = ⊥
  · rw [ite_eq_left hn, hn, B.value_bot, hs.1]
  rw [ite_eq_right hn]
  obtain ⟨_, t, ht, rfl⟩ := hs
  obtain ⟨Q, hQ, hL⟩ := exists_face T N
  have hv := mt G.eq_bot_of_relative_eq_bot hn
  rw [← B.descends N le_top Q hQ hL]
  unfold HeightBlock.faceValue HeightBlock.moment
  split_ifs with hd <;> unfold LeviSpaces.relative at hd
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [ht c] with u hu
    by_cases hf : B.block.f c u = 0
    · simp [HeightBlock.faceTerm, hf]
    obtain ⟨ht', y, he⟩ := hu hf
    rw [HeightBlock.faceTerm, leviFaceWeight_segment T.root T.levi (B.admissible.positive c u hf)
      hQ hL hv ht' he, ite_eq_left hd, Complex.ofReal_mul, mul_right_comm]
  · refine Finset.sum_eq_zero fun c _ => integral_eq_zero_of_ae ?_
    filter_upwards [ht c] with u hu
    by_cases hf : B.block.f c u = 0
    · simp [HeightBlock.faceTerm, hf]
    obtain ⟨ht', y, he⟩ := hu hf
    rw [HeightBlock.faceTerm, leviFaceWeight_segment T.root T.levi (B.admissible.positive c u hf)
      hQ hL hv ht' he, ite_eq_right hd, Complex.ofReal_zero, zero_mul, Pi.zero_apply]

end LeviBlock
end Langlands.Endoscopy.Weighted
