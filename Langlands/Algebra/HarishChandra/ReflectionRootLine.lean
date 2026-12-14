import Langlands.Algebra.HarishChandra.RegularReflectionOrbit

/-! # Intersections of complex Weyl orbits with root lines -/

set_option autoImplicit false
noncomputable section

namespace Langlands.Algebra.HarishChandra.ReflectionRoot

open private pull from Langlands.Algebra.HarishChandra.RegularReflectionOrbit

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {H : LieSubalgebra ℂ L} (i : ReflectionRoot H)

local notation "V" => H →ₗ[ℂ] ℂ
local notation "W" => rootReflectionGroup H

section
variable [Fintype (rootReflectionGroup H)]

/-- The sum of squares of evaluations on the orbit of a coroot, counted
with the full group multiplicity. -/
def corootOrbitSquare (x : V) : ℂ := ∑ w : W, (w.val x i.coroot) ^ 2

omit [FiniteDimensional ℂ L] in
theorem corootOrbitSquare_invariant (x : V) (w : W) :
    i.corootOrbitSquare (w.val x) = i.corootOrbitSquare x :=
  Equiv.sum_comp (Equiv.mulRight w) (fun u : W => (u.val x i.coroot) ^ 2)

theorem corootOrbitSquare_root_ne_zero (hC : IsSplitCartan H) :
    i.corootOrbitSquare i.root ≠ 0 := by
  have hp : 0 < (i.corootOrbitSquare i.root).re := by
    rw [corootOrbitSquare, Complex.re_sum]
    apply Finset.sum_pos' _ ⟨1, Finset.mem_univ _, ?_⟩
    · intro w _
      obtain ⟨j,hj,-⟩ := pull i hC w
      obtain ⟨k,hk⟩ := i.exists_int j hC
      rw [hj,hk]
      simpa [sq, Complex.mul_re] using sq_nonneg (k : ℝ)
    · change 0 < (i.root i.coroot ^ 2).re
      rw [i.two]
      norm_num [sq,Complex.mul_re]
  exact fun h => (ne_of_gt hp) (by simp [h])

omit [FiniteDimensional ℂ L] in
private theorem reflection_square_identity (x : V) (c : ℂ) :
    i.corootOrbitSquare (x + c • i.root) +
      i.corootOrbitSquare (i.reflection.val (x + c • i.root)) =
    i.corootOrbitSquare x + i.corootOrbitSquare (i.reflection.val x) +
      2 * c * (c + x i.coroot) * i.corootOrbitSquare i.root := by
  simp only [corootOrbitSquare, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  simp only [reflection_apply, map_add, map_sub, map_smul, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, i.two]
  ring

end

set_option maxHeartbeats 60000 in
/-- An orbit meets a translate of the complex root line through one of
its points only in that point and its reflection. -/
theorem eq_or_reflection_of_smul (hC : IsSplitCartan H) (x : V) (w : W) (c : ℂ)
    (he : w.val x = x + c • i.root) : w.val x = x ∨ w.val x = i.reflection.val x := by
  classical
  let : Finite W := hC.finite_rootReflectionGroup
  let : Fintype W := Fintype.ofFinite _
  have h := i.reflection_square_identity x c
  rw [← he, i.corootOrbitSquare_invariant _ i.reflection, i.corootOrbitSquare_invariant,
    i.corootOrbitSquare_invariant] at h
  have hz : 2 * c * (c + x i.coroot) * i.corootOrbitSquare i.root = 0 := by
    exact (add_left_cancel (h.symm.trans (add_zero _).symm))
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (i.corootOrbitSquare_root_ne_zero hC)) with h | h
  · have hc := (mul_eq_zero.mp h).resolve_left two_ne_zero
    exact Or.inl (by rw [he,hc,zero_smul,add_zero])
  · exact Or.inr (by rw [he, eq_neg_of_add_eq_zero_left h, neg_smul, ← sub_eq_add_neg, reflection_apply])

omit [FiniteDimensional ℂ L] in
theorem inverse_orbit_mul_reflection (ν : V) (w : W) :
    (w * i.reflection).val.symm ν = i.reflection.val (w.val.symm ν) := by
  have h : i.reflection⁻¹ = i.reflection := inv_eq_of_mul_eq_one_right i.reflection_mul_self
  change ((w * i.reflection)⁻¹).val ν = _
  rw [mul_inv_rev, h]
  rfl

omit [FiniteDimensional ℂ L] in
theorem inverse_orbit_coroot_ne_zero {ν : V} (hν : Function.Injective fun w : W => w.val ν)
    (w : W) : w.val.symm ν i.coroot ≠ 0 := by
  intro h
  have he : (w * i.reflection).val.symm ν = w.val.symm ν := by
    rw [inverse_orbit_mul_reflection,reflection_apply,h,zero_smul,sub_zero]
  have he' : w * i.reflection = w := inv_injective (hν (a₁ := (w * i.reflection)⁻¹) (a₂ := w⁻¹) he)
  have hi : i.reflection = 1 := mul_left_cancel (he'.trans (mul_one w).symm)
  have ha := i.reflection_apply i.root
  rw [hi, i.two] at ha
  change i.root = i.root - (2 : ℂ) • i.root at ha
  exact i.root_ne_zero ((smul_eq_zero.mp (sub_eq_self.mp ha.symm)).resolve_left two_ne_zero)

/-- In a free orbit, inverse-action indices whose weights differ by a
multiple of the root are equal or differ by right reflection. -/
theorem inverse_orbit_eq_or_mul_reflection (hC : IsSplitCartan H) {ν : V}
    (hν : Function.Injective fun w : W => w.val ν) (j k : W) (c : ℂ)
    (he : k.val.symm ν = j.val.symm ν + c • i.root) : k = j ∨ k = j * i.reflection := by
  have ha : (k⁻¹ * j).val (j.val.symm ν) = k.val.symm ν := by
    change k.val.symm (j.val (j.val.symm ν)) = _
    rw [LinearEquiv.apply_symm_apply]
  have hinj : Function.Injective fun w : W => w.val.symm ν :=
    hν.comp inv_injective
  have hd := i.eq_or_reflection_of_smul hC _ _ c (ha.trans he)
  rw [ha, ← i.inverse_orbit_mul_reflection] at hd
  exact hd.imp (fun h => hinj h) fun h => hinj h

end Langlands.Algebra.HarishChandra.ReflectionRoot
