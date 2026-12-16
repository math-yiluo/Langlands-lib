import Langlands.Endoscopy.Parameter.UnitaryExtension

/-!
# Reconstruction of a unitary L-group section from an index-two subgroup

The values on `H` and at the lift `c` determine both cosets. The relations for moving
`c` past `H` and for its square suffice for the resulting function to be a section.
-/

namespace Langlands.Endoscopy.Parameter.UnitaryExtension

open Matrix
universe u
variable {W : Type u} [Group W] {H : Subgroup W} {N : ℕ}
variable (l : Lift H) (ρ : H →* GL (Fin N) ℂ) (C : GL (Fin N) ℂ)

private theorem normal_form (w : W) : ∃ h : H, w = h.val ∨ w = h.val * l.c := by
  by_cases hw : w ∈ H
  · exact ⟨⟨w, hw⟩, Or.inl rfl⟩
  · have hh : w * l.c⁻¹ ∈ H := by
      simp [Subgroup.mul_mem_iff_of_index_two l.index, hw, l.outside]
    exact ⟨⟨_, hh⟩, Or.inr (inv_mul_cancel_right w l.c).symm⟩

private theorem move_lift (h : H) : l.c * (l.data.c h).val = h.val * l.c := by
  simp [Lift.data, ConjugationData.ofLift, ← mul_assoc]

private theorem lift_square : l.c * l.c = l.data.d.val := (pow_two l.c).symm

/-- The first branch of the reconstruction formula. -/
theorem reconstruct_coe (h : H) : reconstruct l ρ C h.val = ρ h := by
  classical
  simp [reconstruct]

/-- The second branch in normal form. -/
theorem reconstruct_mul_c (h : H) : reconstruct l ρ C (h.val * l.c) = ρ h * C := by
  classical
  have ho : h.val * l.c ∉ H := by
    simp [Subgroup.mul_mem_iff_of_index_two l.index, l.outside]
  simp [reconstruct, ho]

private theorem reconstruct_c : reconstruct l ρ C l.c = C := by
  simpa using reconstruct_mul_c l ρ C 1

private theorem reconstruct_left_subgroup (h : H) (w : W) :
    reconstruct l ρ C (h.val * w) = ρ h * reconstruct l ρ C w := by
  obtain ⟨k, rfl | rfl⟩ := normal_form l w
  · rw [← Subgroup.coe_mul, reconstruct_coe, map_mul, reconstruct_coe]
  · rw [← mul_assoc, ← Subgroup.coe_mul, reconstruct_mul_c, map_mul,
      reconstruct_mul_c, mul_assoc]

private theorem reconstruct_left_lift (r : Relations l ρ C) (w : W) :
    reconstruct l ρ C (l.c * w) = C * theta N (reconstruct l ρ C w) := by
  obtain ⟨k, hk⟩ := normal_form l w
  obtain ⟨h, rfl⟩ := l.data.c.surjective k
  rcases hk with rfl | rfl
  · rw [move_lift, reconstruct_mul_c, reconstruct_coe, r.1]
  · rw [← mul_assoc, move_lift, mul_assoc, lift_square, reconstruct_left_subgroup,
      reconstruct_coe, reconstruct_mul_c, map_mul, ← mul_assoc, ← r.1, mul_assoc, r.2]

/-- The lift relations give the crossed homomorphism law for the matrix coordinate. -/
theorem reconstruct_mul (r : Relations l ρ C) (x y : W) :
    reconstruct l ρ C (x * y) =
      reconstruct l ρ C x * action H l.index N x (reconstruct l ρ C y) := by
  classical
  obtain ⟨h, rfl | rfl⟩ := normal_form l x
  · rw [reconstruct_left_subgroup, reconstruct_coe]
    simp [action]
  · rw [mul_assoc, reconstruct_left_subgroup, reconstruct_left_lift l ρ C r,
      reconstruct_mul_c, mul_assoc]
    simp [action, Subgroup.mul_mem_iff_of_index_two l.index, l.outside]

/-- Every section satisfies the lift relations. -/
theorem Section.relations (s : Section H l.index N) :
    Relations l s.restrict (s.hom l.c).left := by
  classical
  constructor
  · intro h
    have e := congrArg (fun w => (s.hom w).left) (move_lift l h).symm
    simpa [Section.restrict, s.proj, action, l.outside] using e
  · have e := congrArg (fun w => (s.hom w).left) (lift_square l)
    simpa [Section.restrict, s.proj, action, l.outside] using e

/-- A section is recovered pointwise from its restriction and the matrix of the lift. -/
theorem Section.left_eq_reconstruct (s : Section H l.index N) (w : W) :
    (s.hom w).left = reconstruct l s.restrict (s.hom l.c).left w := by
  classical
  obtain ⟨h, rfl | rfl⟩ := normal_form l w
  · rw [reconstruct_coe]
    rfl
  · rw [reconstruct_mul_c]
    simp [Section.restrict, s.proj, action]

/-- Reconstruction with a prescribed restriction and lift matrix. -/
theorem reconstruction : ReconstructionStatement.{u} := by
  intro W _ H l N _
  refine ⟨fun ρ C => ?_, Section.left_eq_reconstruct l⟩
  constructor
  · intro r
    let f : W →* LGroup H l.index N :=
      { toFun := fun w => ⟨reconstruct l ρ C w, w⟩
        map_one' := SemidirectProduct.ext ((reconstruct_coe l ρ C 1).trans (map_one ρ)) rfl
        map_mul' := fun x y => SemidirectProduct.ext (reconstruct_mul l ρ C r x y) rfl }
    exact ⟨⟨f, fun _ => rfl⟩, MonoidHom.ext (reconstruct_coe l ρ C), reconstruct_c l ρ C⟩
  · rintro ⟨s, rfl, rfl⟩
    exact s.relations l

end Langlands.Endoscopy.Parameter.UnitaryExtension
