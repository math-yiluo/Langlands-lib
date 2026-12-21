import Langlands.Endoscopy.Weighted.LocalFaceProjection
import Langlands.LinearAlgebra.GMFamiliesRoots

/-! # The wall normal of a local chamber height difference -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open GroupScheme Nonstandard GMFamily InvariantCut
open scoped RealInnerProductSpace ValuativeRel

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

section Geometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {A : Submodule ℝ E} {P Q : Finset E} {v : A}

/-- A point of the common wall, with the roots vanishing there recorded by their
restrictions to the line normal to the wall. -/
structure ChamberWall (R : Finset E) (A : Submodule ℝ E) (P Q : Finset E) (v : A) where
  point : A
  left : posSet R point.val ⊆ P
  right : posSet R point.val ⊆ Q
  zero (r : E) (hr : r ∈ R) : ⟪r, point.val⟫ = 0 ↔ ∃ t : ℝ, restrictedRoot A r = t • v

namespace ChamberWall

private theorem inner_pos {x : A} (hp : P = posSet R x.val) (hv : v ∈ simpleRoots A P) :
    0 < ⟪v, x⟫ := by
  classical
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hv).1
  rw [inner_restrictedRoot_subtype]
  rw [hp] at hr
  exact (mem_posSet_iff.mp hr).2

theorem nonempty (hp : P ∈ parabolics R A) (hq : Q ∈ parabolics R A)
    (hv : IsAdjacentAlong R A P Q v) : Nonempty (ChamberWall R A P Q v) := by
  obtain ⟨x₀, hx, hp⟩ := mem_parabolics_iff.mp hp
  obtain ⟨y₀, hy, hq⟩ := mem_parabolics_iff.mp hq
  let x : A := ⟨x₀, hx.1⟩
  let y : A := ⟨y₀, hy.1⟩
  have hvx : 0 < ⟪v, x⟫ := inner_pos hp hv.1
  have hvy : 0 < -⟪v, y⟫ := by rw [← inner_neg_left]; exact inner_pos hq hv.2.1
  let z := (-⟪v, y⟫) • x + ⟪v, x⟫ • y
  have hvz : ⟪v, z⟫ = 0 := by
    dsimp only [z]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    ring
  have hzero (r : E) (t : ℝ) (ht : restrictedRoot A r = t • v) : ⟪r, z.val⟫ = 0 := by
    rw [← inner_restrictedRoot_subtype, ht, real_inner_smul_left, hvz, mul_zero]
  have hval (r : E) : ⟪r, z.val⟫ = -⟪v, y⟫ * ⟪r, x₀⟫ + ⟪v, x⟫ * ⟪r, y₀⟫ := by
    simp only [z, x, y, Submodule.coe_add, Submodule.coe_smul, inner_add_right,
      real_inner_smul_right]
  have hpos (r : E) (hr : r ∈ posSet R z.val) : r ∈ P ∧ r ∈ Q := by
    obtain ⟨hr, hz⟩ := mem_posSet_iff.mp hr
    have hiff := hv.2.2 r hr (fun t ht => hz.ne' (hzero r t ht))
    suffices hu : r ∈ P from ⟨hu, hiff.mp hu⟩
    by_contra hu
    have hu' := mt hiff.mpr hu
    rw [hp, mem_posSet_iff, and_iff_right hr, not_lt] at hu
    rw [hq, mem_posSet_iff, and_iff_right hr, not_lt] at hu'
    rw [hval] at hz
    exact hz.not_ge (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hvy.le hu)
      (mul_nonpos_of_nonneg_of_nonpos hvx.le hu'))
  refine ⟨⟨z, fun r hr => (hpos r hr).1, fun r hr => (hpos r hr).2, fun r hr =>
    ⟨?_, fun ⟨t, ht⟩ => hzero r t ht⟩⟩⟩
  intro hz
  by_contra! hn
  have hr0 : restrictedRoot A r ≠ 0 := by simpa using hn 0
  have hiff := hv.2.2 r hr hn
  rw [hp, hq, mem_posSet_iff, mem_posSet_iff, and_iff_right hr, and_iff_right hr] at hiff
  rw [hval] at hz
  rcases lt_or_gt_of_ne (hx.2 r hr hr0) with h | h
  · have h' : ⟪r, y₀⟫ < 0 := lt_of_le_of_ne (not_lt.mp (mt hiff.mpr h.not_gt)) (hy.2 r hr hr0)
    exact (add_neg (mul_neg_of_pos_of_neg hvy h) (mul_neg_of_pos_of_neg hvx h')).ne hz
  · exact (add_pos (mul_pos hvy h) (mul_pos hvx (hiff.mp h))).ne' hz

theorem mem_faceSpace (W : ChamberWall R A P Q v) (hR : IsRootSet R)
    {x : A} (hx : ⟪v, x⟫ = 0) : x.val ∈ faceSpace R A (posSet R W.point.val) := by
  refine (mem_faceSpace_posSet hR A).mpr ⟨x.property, fun r hr hz => ?_⟩
  obtain ⟨t, ht⟩ := (W.zero r hr).mp hz
  rw [← inner_restrictedRoot_subtype, ht, real_inner_smul_left, hx, mul_zero]

theorem changed_pos (hp : P ∈ parabolics R A) (hv : IsAdjacentAlong R A P Q v)
    {r : E} (hr : r ∈ P) (hr' : r ∉ Q) : 0 < ⟪r, v.val⟫ := by
  obtain ⟨x, hx, hP⟩ := mem_parabolics_iff.mp hp
  have h := hr
  rw [hP, mem_posSet_iff] at h
  have hvx : 0 < ⟪v, (⟨x, hx.1⟩ : A)⟫ := inner_pos hP hv.1
  have hne : ¬ ∀ t : ℝ, restrictedRoot A r ≠ t • v :=
    fun hn => hr' ((hv.2.2 r h.1 hn).mp hr)
  push Not at hne
  obtain ⟨t, ht⟩ := hne
  have hx' : 0 < ⟪restrictedRoot A r, (⟨x, hx.1⟩ : A)⟫ := by
    rw [inner_restrictedRoot_subtype]; exact h.2
  rw [ht, real_inner_smul_left] at hx'
  have ht' := pos_of_mul_pos_left hx' hvx.le
  have hv' : v ≠ 0 := fun h0 => by rw [h0, inner_zero_left] at hvx; exact lt_irrefl _ hvx
  rw [← inner_restrictedRoot_subtype, ht, real_inner_smul_left]
  exact mul_pos ht' (real_inner_self_pos.mpr hv')

end ChamberWall
end Geometry

namespace LocalLieFamily
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D} (U : LocalLieFamily C e)
local notation "R" => InvariantCut.relativeRoots e ρ Set.univ
local notation "A" => inside e ρ S

/-- For adjacent chambers the negative height at a radical point belongs to
the normal line, before determining its sign. -/
theorem exists_neg_chamberHeight_smul (hc : C.Integral) (hd : LeviDirections ρ S)
    (he : InvariantFrame ρ e) (P Q : parabolics R A) (v : A)
    (hv : IsAdjacentAlong R A P.val Q.val v)
    {n : rationalPoints C.G} (hn : n ∈ C.radical (C.chartVector (C.chamberEquiv e Q))) :
    ∃ t : ℝ, -U.chamberHeight (C.chamberEquiv e) n P.val = t • v := by
  obtain ⟨W⟩ := ChamberWall.nonempty P.property Q.property hv
  have hw : posSet R W.point.val ∈ faces R A := mem_faces_iff.mpr ⟨_, W.point.property, rfl⟩
  obtain ⟨ν, hs, hν⟩ := C.exists_face_vector e _ hw
  have hp := W.left
  have hq := W.right
  rw [hν] at hp hq
  have hz := (C.faceChart hc ν).orthogonal_of_radical hs U hd he P Q hp hq hn
  have hr := InvariantCut.isRootSet_univ hd he
  suffices hu : U.chamberHeight (C.chamberEquiv e) n P.val ∈ Submodule.span ℝ {v} by
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hu
    exact ⟨-t, (congrArg Neg.neg ht.symm).trans (_root_.neg_smul t v).symm⟩
  rw [← Submodule.orthogonal_orthogonal (Submodule.span ℝ {v}), Submodule.mem_orthogonal]
  intro x hx
  have hx' := W.mem_faceSpace hr (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hx)
  rw [hν, Direction.faceSpace_eq e _ C.invariantCut hs (Set.subset_univ S) hr, Set.univ_inter] at hx'
  exact (Submodule.mem_orthogonal _ _).mp hz x.val.val hx'

end LocalLieFamily
end Langlands.Endoscopy.Weighted
