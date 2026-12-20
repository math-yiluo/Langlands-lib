import Langlands.Endoscopy.Weighted.LeviWeight
import Langlands.LinearAlgebra.GMFamilySimpleRootFaces

/-! # Normal spaces of intermediate Levis -/

noncomputable section
open Classical
open scoped RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted.ChamberWeight
open GMFamily

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {R : Finset E} {a U : Submodule ℝ E}

/-- The orthogonal complement inside `a` is involutive on subspaces of `a`. -/
theorem normal_normal (h : U ≤ a) : normal a (normal a U) = U := by
  simpa only [normal, inf_comm] using Submodule.orthogonal_inf_orthogonal_inf_of_le h

/-- The common kernel of the selected roots in `a` is the Levi space of
any point regular in this kernel. Relative orthogonal complement recovers the span. -/
theorem normalSpan : NormalSpanStatement.{u} := by
  intro E _ _ _ R a hR ha Ω α hα s
  let U := Submodule.span ℝ (directions a α '' (s : Set Ω))
  have hUa : U ≤ a := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, _, rfl⟩
    exact (restrictedRoot a (α i)).property
  let L := normal a U
  obtain ⟨p, hp⟩ := exists_regular R L
  have hpa : p ∈ a := hp.1.1
  have hL : L = leviSpaceOf R p := by
    apply le_antisymm
    · intro y hy
      apply mem_leviSpaceOf_iff.mpr
      intro β hβ hβp
      have hz : restrictedRoot L β = 0 := by_contra fun hn => hp.2 β hβ hn hβp
      exact (restrictedRoot_eq_zero_iff_forall_inner L β).mp hz y hy
    · intro y hy
      have hya := leviSpaceOf_le_of_mem ha hpa hy
      refine ⟨hya, mem_orthogonal_span_iff.mpr ?_⟩
      rintro _ ⟨i, hi, rfl⟩
      rw [directions, inner_restrictedRoot hya]
      apply mem_leviSpaceOf_iff.mp hy _ (hα i)
      rw [← inner_restrictedRoot hpa]
      exact mem_orthogonal_span_iff.mp hp.1.2 _ ⟨i, hi, rfl⟩
  have hmem := (mem_leviSpaces_iff_exists_point hR ha).mpr ⟨p, hpa, hL⟩
  refine ⟨⟨L, hmem⟩, normal_normal hUa, ?_⟩
  intro M hM
  apply Subtype.ext
  exact (normal_normal ((mem_leviSpaces_iff hR ha _).mp M.prop).1).symm.trans
    (congrArg (normal a) hM)

/-- Removing the normal directions from the relative space of `a` leaves
exactly the relative space of the intermediate Levi. -/
theorem relativeSpace_inf_normal_orthogonal (R : Finset E) (h : U ≤ a) :
    relativeSpace R a ⊓ (normal a U)ᗮ = relativeSpace R U := by
  rw [relativeSpace, inf_right_comm]
  exact congrArg (· ⊓ (centralSpace R)ᗮ) (normal_normal h)

end Langlands.Endoscopy.Weighted.ChamberWeight
