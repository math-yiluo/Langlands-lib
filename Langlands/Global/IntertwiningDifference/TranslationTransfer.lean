import Langlands.Global.AdelicLocalFinitenessStatement

/-! # Transfer of translation polynomials -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Polynomial
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.AdelicGroupPoints

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}

/-- If `Φ(g) = κ Φ₁(s g)` for all `g`, a translation polynomial of `Φ₁` in `t₁` is one of `Φ` in
the conjugate `s⁻¹ t₁ s`. -/
theorem IsTranslationPolynomialSolution.of_left_mul {Φ Φ₁ : AdelicGroupPoints F G → ℂ}
    {s t₁ : AdelicGroupPoints F G} {D : ℂ[X]} (κ : ℂ) (hΦ : ∀ g, Φ g = κ * Φ₁ (s * g))
    (h : IsTranslationPolynomialSolution t₁ D Φ₁) :
    IsTranslationPolynomialSolution (s⁻¹ * t₁ * s) D Φ := by
  intro g
  have hpow : ∀ k : ℕ, s * ((s⁻¹ * t₁ * s) ^ k * g) = t₁ ^ k * (s * g) := by
    intro k
    have h₁ : (s⁻¹ * t₁ * s) ^ k = s⁻¹ * t₁ ^ k * s := by
      simpa only [inv_inv] using conj_pow (a := s⁻¹) (b := t₁) (i := k)
    rw [h₁]
    group
  calc ∑ k ∈ Finset.range (D.natDegree + 1), D.coeff k * Φ ((s⁻¹ * t₁ * s) ^ k * g)
      = κ * ∑ k ∈ Finset.range (D.natDegree + 1), D.coeff k * Φ₁ (t₁ ^ k * (s * g)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hΦ, hpow]
        ring
    _ = 0 := by rw [h (s * g), mul_zero]

/-- A finite combination of solutions, multiplied by a function invariant under left translation
by `t`, is again a solution. -/
theorem IsTranslationPolynomialSolution.mul_sum {Ix : Type*} (S : Finset Ix)
    {t : AdelicGroupPoints F G} {D : ℂ[X]} {ρ : AdelicGroupPoints F G → ℂ}
    (hρ : ∀ g, ρ (t * g) = ρ g) (c : Ix → ℂ) {Φ : Ix → AdelicGroupPoints F G → ℂ}
    (h : ∀ v ∈ S, IsTranslationPolynomialSolution t D (Φ v)) :
    IsTranslationPolynomialSolution t D (fun g => ρ g * ∑ v ∈ S, c v * Φ v g) := by
  intro g
  have hρk : ∀ k : ℕ, ρ (t ^ k * g) = ρ g := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_assoc, hρ, ih]
  calc ∑ k ∈ Finset.range (D.natDegree + 1),
        D.coeff k * (ρ (t ^ k * g) * ∑ v ∈ S, c v * Φ v (t ^ k * g))
      = ρ g * ∑ v ∈ S, c v * ∑ k ∈ Finset.range (D.natDegree + 1),
          D.coeff k * Φ v (t ^ k * g) := by
        simp_rw [hρk, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun k _ => ?_
        ring
    _ = 0 := by
        rw [Finset.sum_eq_zero fun v hv => by rw [h v hv g, mul_zero], mul_zero]

end Langlands.Global.AdelicGroupPoints
