import Mathlib.Algebra.Group.Commute.Units
import Mathlib.Algebra.Group.Subgroup.Basic

/-! # Changing a complex reflection representative by a centralizer element -/

set_option autoImplicit false

namespace Langlands.RealReductive

variable {K : Type*} [Group K]

/-- The value at conjugation of the coboundary associated to `n`. -/
def conjugationCocycle (σ : K →* K) (n : K) : K := n⁻¹ * σ n

/-- Taking the inverse representative interchanges the left and right conventions
for the conjugation cocycle, with inversion of its value. -/
theorem conjugationCocycle_inv (σ : K →* K) (n : K) :
    conjugationCocycle σ n⁻¹ = (σ n * n⁻¹)⁻¹ := by
  simp [conjugationCocycle, mul_inv_rev]

/-- A cocycle that differs from `c` by the coboundary of an element commuting with
`c` becomes exactly `c` after changing the representative on the right. -/
theorem conjugationCocycle_mul_inv_of_eq_mul_coboundary
    (σ : K →* K) {n c t : K}
    (h : conjugationCocycle σ n = c * conjugationCocycle σ t)
    (ht : Commute t c) :
    conjugationCocycle σ (n * t⁻¹) = c := by
  calc
    conjugationCocycle σ (n * t⁻¹) = t * conjugationCocycle σ n * (σ t)⁻¹ := by
      simp only [conjugationCocycle, mul_inv_rev, inv_inv, map_mul, map_inv, mul_assoc]
    _ = c * (t * conjugationCocycle σ t * (σ t)⁻¹) := by
      rw [h, ← mul_assoc t c, ht.eq]
      simp only [mul_assoc]
    _ = c := by
      have hcancel : t * conjugationCocycle σ t * (σ t)⁻¹ = 1 := by
        simp [conjugationCocycle, ← mul_assoc]
      rw [hcancel, mul_one]

/-- The change by `t⁻¹` preserves subgroup membership and conjugation on every
element of the family centralized by `t`. -/
theorem adjust_conjugationCocycle_in_subgroup
    {B ι : Type*} [Monoid B] (σ : Bˣ →* Bˣ) (L : Subgroup Bˣ) (X : ι → B)
    {n c t : Bˣ} (hn : n ∈ L) (ht : t ∈ L)
    (hcentralizes : ∀ i, Commute (t : B) (X i)) (hcommute : Commute t c)
    (hcocycle : conjugationCocycle σ n = c * conjugationCocycle σ t) :
    n * t⁻¹ ∈ L ∧
      (∀ i, (↑(n * t⁻¹) : B) * X i * ↑((n * t⁻¹)⁻¹) = (n : B) * X i * ↑n⁻¹) ∧
      conjugationCocycle σ (n * t⁻¹) = c := by
  refine ⟨L.mul_mem hn (L.inv_mem ht), ?_,
    conjugationCocycle_mul_inv_of_eq_mul_coboundary σ hcocycle hcommute⟩
  intro i
  simp only [Units.val_mul, mul_inv_rev, inv_inv, mul_assoc]
  rw [← mul_assoc (↑t⁻¹ : B) (X i), (hcentralizes i).units_inv_left.eq]
  simp [mul_assoc, Units.inv_mul_cancel_left]

end Langlands.RealReductive
