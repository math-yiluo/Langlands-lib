import Langlands.Endoscopy.Weighted.FaceDescent
import Langlands.Endoscopy.Weighted.WeightProjectionProof
import Langlands.Endoscopy.Weighted.HeightBlockRestriction
import Langlands.LinearAlgebra.GMFamilyCoarseFamilies

/-! # Face sections for centralizer descent: existence and selected faces -/

noncomputable section
open Classical
open scoped RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted.ChamberWeight
open GMFamily

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- If every nonzero restriction to `b` of a root of `R` is proportional to the
restriction of a root of `R'`, then at a point `x ∈ b` the center of the Levi
of `R'` at `x` lies in the center of the Levi of `R` at `x`. -/
theorem centralSpace_leviRoots_le_of_compatible {R' R : Finset E} {b : Submodule ℝ E}
    (hR' : IsRootSet R') (hb : IsLeviSpace R' b) (hR : IsRootSet R)
    (hc : ∀ α ∈ R, restrictedRoot b α ≠ 0 →
      ∃ β ∈ R', ∃ r : ℝ, restrictedRoot b α = r • restrictedRoot b β)
    {x : E} (hx : x ∈ b) :
    centralSpace (leviRoots R' (posSet R' x)) ≤ centralSpace (leviRoots R (posSet R x)) := by
  intro y hy
  have hyb : y ∈ b := Weighted.centralSpace_le_of_isLeviSpace
    (isLeviSpace_leviRoots_of_mem_faces hR' hb (mem_faces_iff.mpr ⟨x, hx, rfl⟩)) hy
  simp only [centralSpace, Submodule.mem_iInf,
    Submodule.mem_orthogonal_singleton_iff_inner_right] at hy ⊢
  intro α hα
  obtain ⟨hαR, hαx⟩ := (mem_leviRoots_posSet hR).mp hα
  rw [← inner_restrictedRoot hyb]
  by_cases h0 : restrictedRoot b α = 0
  · simp [h0]
  obtain ⟨β, hβ, r, hr⟩ := hc α hαR h0
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact h0 (by simpa using hr)
  have hβx : ⟪β, x⟫ = 0 := by
    have h := inner_restrictedRoot (a := b) (x := α) hx
    rw [hr, hαx, Submodule.coe_smul, real_inner_smul_left, inner_restrictedRoot hx] at h
    exact (mul_eq_zero.mp h).resolve_left hr0
  have hβy := hy β ((mem_leviRoots_posSet hR').mpr ⟨hβ, hβx⟩)
  rw [hr, Submodule.coe_smul, real_inner_smul_left, inner_restrictedRoot hyb, hβy, mul_zero]

/-- Face sections exist under compatibility of the restricted root directions. -/
theorem nonempty_faceSections {R' R : Finset E} {b a : Submodule ℝ E}
    (hR' : IsRootSet R') (hb : IsLeviSpace R' b) (hR : IsRootSet R) (hba : b ≤ a)
    (hc : ∀ α ∈ R, restrictedRoot b α ≠ 0 →
      ∃ β ∈ R', ∃ r : ℝ, restrictedRoot b α = r • restrictedRoot b β) :
    Nonempty (FaceSections R' R b a) := by
  let x : Finset E → E := fun Q =>
    if h : ∃ q ∈ b, Q = posSet R' q then h.choose else 0
  have hx : ∀ Q ∈ faces R' b, x Q ∈ b ∧ posSet R' (x Q) = Q := by
    intro Q hQ
    have h := mem_faces_iff.mp hQ
    have hxQ : x Q = h.choose := by simp only [x, h, dite_true]
    rw [hxQ]
    exact ⟨h.choose_spec.1, h.choose_spec.2.symm⟩
  refine ⟨⟨x, fun Q =>
      (WeightProjection.exists_transverseOffset (leviRoots R (posSet R (x Q))) hba).choose,
    hx, fun Q hQ => ?_, fun Q _ => (WeightProjection.exists_transverseOffset _ hba).choose_spec⟩⟩
  have h := centralSpace_leviRoots_le_of_compatible hR' hb hR hc (hx Q hQ).1
  rwa [(hx Q hQ).2] at h

/-- On the support of descent, the selected set is a face of `R` in `a` whose
space is the given Levi space. -/
theorem FaceSections.selected_mem_faces {R' R : Finset E} {b a : Submodule ℝ E}
    (hR' : IsRootSet R') (hb : IsLeviSpace R' b) (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hba : b ≤ a) (D : FaceSections R' R b a) {Q : Finset E} (hQ : Q ∈ faces R' b)
    {L : Submodule ℝ E} (hL : L ∈ D.support Q) :
    D.selected Q L ∈ faces R a ∧ faceSpace R a (D.selected Q L) = L := by
  have hxb := (D.represents Q hQ).1
  have hB : posSet R (D.x Q) ∈ faces R a := mem_faces_iff.mpr ⟨D.x Q, hba hxb, rfl⟩
  simp only [FaceSections.support, Finset.mem_filter] at hL
  have hzb : centralSpace (leviRoots R' Q) ≤ b :=
    Weighted.centralSpace_le_of_isLeviSpace (isLeviSpace_leviRoots_of_mem_faces hR' hb hQ)
  obtain ⟨hT, hTL⟩ := faceSpace_descentSection (isRootSet_leviRoots hR hB)
    (isLeviSpace_leviRoots_of_mem_faces hR ha hB) (D.centers Q hQ) hzb hba
    (D.transverse Q hQ) hL.1 hL.2
  exact ⟨HeightBlock.union_mem_faces hR hB hT, (HeightBlock.faceSpace_union R a _ _).trans hTL⟩

/-- **Face sections** for centralizer descent: they exist under compatibility of
the restricted root directions, and every selected set on the support of
descent is a face with the given Levi space. -/
theorem faceSections : FaceSectionsStatement.{u} := by
  intro E _ _ _ R' R b a hR' hb hR ha hba
  exact ⟨nonempty_faceSections hR' hb hR hba,
    fun D Q hQ L hL => D.selected_mem_faces hR' hb hR ha hba hQ hL⟩

end Langlands.Endoscopy.Weighted.ChamberWeight
