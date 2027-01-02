import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergAxes
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFormGradings

/-! # The three entries of a unitary Heisenberg Lie algebra -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg.Triple

open Langlands.RealReductive Langlands.LinearLieGroup ClassicalForm
open scoped _root_.Matrix ComplexConjugate
open private s s_rev from Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergTriple

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "r₂" => ((Real.sqrt 2 / 2 : ℝ) : ℂ)

variable {n : ℕ} (T : Triple n)

/-- The upper triangular positions in the ordered triple of indices. -/
def support (k l : Fin n) : Prop :=
  (k = T.i ∧ l = T.j) ∨ (k = T.j ∧ l = T.i.rev) ∨ (k = T.i ∧ l = T.i.rev)

theorem upper_positions (x : ℂ × ℝ) (k l : Fin n) (h : T.upper x k l ≠ 0) :
    ((k = T.i ∧ l = T.j ∨ k = T.j ∧ l = T.i.rev) ∧ x.1 ≠ 0) ∨
    (k = T.i ∧ l = T.i.rev ∧ x.2 ≠ 0) := by
  change T.corner.push (upperLog x) k l ≠ 0 at h
  obtain ⟨a, rfl⟩ : ∃ a, k = T.slot a := by
    by_contra! H
    exact h (T.push_row_off _ _ _ H)
  obtain ⟨b, rfl⟩ : ∃ b, l = T.slot b := by
    by_contra! H
    exact h (T.push_col_off _ _ _ H)
  rw [T.push_entry] at h
  fin_cases a <;> fin_cases b <;> simp [upperLog, slot] at h ⊢ <;> tauto

theorem upper_support (x : ℂ × ℝ) (k l : Fin n) (h : T.upper x k l ≠ 0) :
    T.support k l := by
  rcases T.upper_positions x k l h with ⟨h | h, _⟩ | ⟨h, h', _⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨h, h'⟩)

theorem upper_mem_lie (x : ℂ × ℝ) : T.upper x ∈ (unitaryReal n).lieAlgebra := by
  apply (unitaryReal n).mem_lieAlgebra.mpr
  intro t
  refine ⟨T.hom (upperMatrix (t • x)), ?_⟩
  rw [← map_smul, T.exp_upper]
  rfl

private theorem lie_entry {X : Mat n} (hX : X ∈ (unitaryReal n).lieAlgebra) (k l : Fin n) :
    conj (X l.rev k.rev) * s l.rev + s k.rev * X k l = 0 := by
  have h := ((unitaryLie n).mem X).mp hX k l
  change conj (X l.rev k.rev) * (((-1 : ℂˣ) ^ l.rev.val : ℂˣ) : ℂ) +
    (((-1 : ℂˣ) ^ k.rev.val : ℂˣ) : ℂ) * X k l = 0 at h
  simpa [s] using h

private theorem central_re {X : Mat n} (hX : X ∈ (unitaryReal n).lieAlgebra) :
    (X T.i T.i.rev).re = 0 := by
  have h := lie_entry hX T.i T.i.rev
  rw [Fin.rev_rev, s_rev T, mul_comm (s T.i), ← add_mul] at h
  have hz := (mul_eq_zero.mp h).resolve_right (by simp [s])
  have hr := congrArg Complex.re hz
  simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at hr
  linarith

private theorem vanish {X : Mat n} (hX : X ∈ (unitaryReal n).lieAlgebra)
    (he : X T.i T.j = 0) : X T.j T.i.rev = 0 := by
  have h := lie_entry hX T.j T.i.rev
  rw [Fin.rev_rev, T.fixed, he, map_zero, zero_mul, zero_add] at h
  exact (mul_eq_zero.mp h).resolve_left (by simp [s])

/-- Every unitary Lie matrix supported on the three entries has upper coordinates. -/
theorem mem_range_upper (X : Mat n) : X ∈ LinearMap.range T.upper ↔
    X ∈ (unitaryReal n).lieAlgebra ∧ ∀ k l, X k l ≠ 0 → T.support k l := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨T.upper_mem_lie x, T.upper_support x⟩
  rintro ⟨hX, hs⟩
  let z := conj (X T.i T.j / -r₂)
  let t := -(X T.i T.i.rev).im * (T.coeff 2).re
  let x : ℂ × ℝ := (z, t)
  have hp : T.upper x T.i T.j = X T.i T.j := by
    rw [T.upper_plane]
    change -r₂ * conj (conj _) = _
    rw [starRingEnd_self_apply, mul_div_cancel₀ _ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (by positivity)))]
  have hc : T.upper x T.i T.i.rev = X T.i T.i.rev := by
    rw [T.upper_line]
    have h : T.coeff 2 = 1 ∨ T.coeff 2 = -1 := by
      apply sq_eq_one_iff.mp
      rw [sq, T.coeff_sq]
    rcases h with h | h <;> apply Complex.ext <;> simp [x, t, h, T.central_re hX]
  have hq := T.vanish ((unitaryReal n).lieAlgebra.sub_mem hX (T.upper_mem_lie x))
    (by rw [Matrix.sub_apply, hp, sub_self])
  rw [Matrix.sub_apply, sub_eq_zero] at hq
  refine ⟨x, ?_⟩
  ext k l : 1
  by_cases h : T.support k l
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hp
    · exact hq.symm
    · exact hc
  · exact (Classical.byContradiction fun h' => h (T.upper_support x k l h') : T.upper x k l = 0).trans
      (Classical.byContradiction fun h' => h (hs k l h') : X k l = 0).symm

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg.Triple
