import Langlands.Representation.RealReductive.TranslatedCartanChamber
import Langlands.Algebra.HarishChandra.RegularCorootOrbit

/-! # Finite-orbit arguments for chamber directions and wall restrictions -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive

section

variable {W E ι : Type*} [Finite W] [AddCommGroup E] [Module ℝ E]

/-- The directions obtained from a point by words in the wall reflections. -/
def cartanWallOrbit (α : ι → Module.Dual ℝ E) (N : ι → E) (Y : E) : Set E :=
  {X | Relation.ReflTransGen (fun A B => ∃ i, B = A - (2 * α i A) • N i) Y X}

/-- Maximize the seed rate on the reflected directions. Its values there
are among the finitely many rates evaluated at the starting direction. -/
theorem exists_positive_cartanWallOrbit (α : ι → Module.Dual ℝ E) (N : ι → E)
    (s : ι → W → W) (seed : W → Module.Dual ℝ E)
    (hs : ∀ i w X, seed (s i w) X = seed w X - 2 * α i X * seed w (N i))
    (w : W) (hr : ∀ i, seed w (N i) ≠ 0) (hn : seed w ≠ 0) :
    ∃ D, 0 < seed w D ∧ ∀ i, 0 ≤ seed w (N i) → 0 ≤ α i D := by
  obtain ⟨Y, hY⟩ : ∃ Y, 0 < seed w Y := by
    obtain ⟨X, hX⟩ := DFunLike.ne_iff.mp hn
    change seed w X ≠ 0 at hX
    rcases hX.lt_or_gt with hx | hx
    · exact ⟨-X, by simpa only [map_neg, neg_pos]⟩
    · exact ⟨X, hx⟩
  have he (X) (hX : X ∈ cartanWallOrbit α N Y) (k : W) :
      ∃ j, seed k X = seed j Y := by
    unfold cartanWallOrbit at hX
    change Relation.ReflTransGen _ _ _ at hX
    induction hX generalizing k with
    | refl => exact ⟨k, rfl⟩
    | @tail a b _ hab ih =>
      obtain ⟨i, rfl⟩ := hab
      rw [map_sub, map_smul, smul_eq_mul, ← hs]
      exact ih _
  have hfin : (seed w '' cartanWallOrbit α N Y).Finite := by
    apply (Set.finite_range fun j => seed j Y).subset
    rintro _ ⟨X, hX, rfl⟩
    obtain ⟨j, hj⟩ := he X hX w
    exact ⟨j, hj.symm⟩
  have hmem : Y ∈ cartanWallOrbit α N Y := Relation.ReflTransGen.refl
  obtain ⟨_, ⟨D, hD, rfl⟩, hmax⟩ := hfin.exists_maximalFor id _ ⟨_, Y, hmem, rfl⟩
  have hm (X) (hX : X ∈ cartanWallOrbit α N Y) : seed w X ≤ seed w D := by
    by_contra! h
    exact h.not_ge (hmax ⟨X, hX, rfl⟩ h.le)
  refine ⟨D, hY.trans_le (hm Y hmem), ?_⟩
  intro i hi
  have hle := hm _ (Relation.ReflTransGen.tail hD ⟨i, rfl⟩)
  rw [map_sub, map_smul, smul_eq_mul] at hle
  by_contra! h
  have hneg := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg zero_lt_two h) (lt_of_le_of_ne hi (hr i).symm)
  linarith

end

section

variable {E : Type*} [AddCommGroup E] [Module ℂ E]
  {W : Subgroup (E ≃ₗ[ℂ] E)} [Fintype W]

/-- A line through two different points of a finite linear orbit meets
that orbit only at those points. Here the line has real parameter. -/
theorem eq_or_eq_of_cartanOrbit_line (q : E →ₗ[ℝ] ℝ) (ν α : E) (hq : q α ≠ 0)
    (j k l : W) (a b : ℝ) (hb : b ≠ 0)
    (hk : k.val ν = j.val ν + a • α) (hl : l.val ν = j.val ν + b • α) :
    k.val ν = j.val ν ∨ k.val ν = l.val ν := by
  let p (x : E) := ∑ w : W, q (w.val x) ^ 2
  have he (t : W) : p (t.val ν) = p ν :=
    Equiv.sum_comp (Equiv.mulRight t) (fun w : W => q (w.val ν) ^ 2)
  have hp : 0 < p α := Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨1, Finset.mem_univ _, sq_pos_of_ne_zero hq⟩
  let c := ∑ w : W, 2 * q (w.val (j.val ν)) * q (w.val α)
  have hex (t : W) (r : ℝ) (ht : t.val ν = j.val ν + r • α) : r * (c + r * p α) = 0 := by
    have heq : p (t.val ν) = p (j.val ν) + r * (c + r * p α) := by
      rw [ht]
      unfold p c
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro w _
      rw [map_add, ← Complex.coe_smul, map_smul, Complex.coe_smul, map_add, map_smul, smul_eq_mul]
      ring
    rw [he, he] at heq
    exact left_eq_add.mp heq
  have h₁ := hex k a hk
  have h₂ := (mul_eq_zero.mp (hex l b hl)).resolve_left hb
  rcases mul_eq_zero.mp h₁ with ha | ha
  · left; simp [hk, ha]
  · have hab : a = b := mul_right_cancel₀ hp.ne' (by linarith)
    right; rw [hk, hab, hl]

end
end Langlands.RealReductive
