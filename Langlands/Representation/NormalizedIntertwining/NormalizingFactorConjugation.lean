import Langlands.Representation.NormalizedIntertwining.NormalizingFactor

/-!
# The normalizing factor of the inverse permutation at the conjugate parameter

If the pair factors of `σ⁻¹` are the conjugates of those of `σ` (with a sign on the
ε-coefficients), the numerator and denominator of `r(σ⁻¹, ·, -σt̄)` are the conjugates of
those of `r(σ, ·, t)`, the denominator up to the product of the signs. See the paired
Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Polynomial

universe uF

/-- The inversions of `σ⁻¹` are the pairs `(σ j, σ i)` for the inversions `(i, j)` of `σ`. -/
theorem prod_permutationInversions_inv {m : ℕ} (σ : Equiv.Perm (Fin m)) {M : Type*}
    [CommMonoid M] (f : Fin m × Fin m → M) :
    ∏ ab ∈ permutationInversions m σ⁻¹, f ab =
      ∏ ij ∈ permutationInversions m σ, f (σ ij.2, σ ij.1) := by
  refine Finset.prod_nbij' (fun ab => (σ⁻¹ ab.2, σ⁻¹ ab.1)) (fun ij => (σ ij.2, σ ij.1))
    ?_ ?_ ?_ ?_ ?_
  · intro ab hab
    simp only [permutationInversions, Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
    refine ⟨hab.2, ?_⟩
    simpa using hab.1
  · intro ij hij
    simp only [permutationInversions, Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢
    refine ⟨hij.2, ?_⟩
    simpa using hij.1
  · intro ab _
    simp
  · intro ij _
    simp
  · intro ab _
    simp

/-- Complex conjugation of the spectral point `q^{-z}`. -/
theorem spectralPoint_conj (q : ℕ) (z : ℂ) :
    RankinSelberg.spectralPoint q (starRingEnd ℂ z) =
      starRingEnd ℂ (RankinSelberg.spectralPoint q z) := by
  unfold RankinSelberg.spectralPoint
  have harg : (q : ℂ).arg ≠ Real.pi := by
    rw [Complex.natCast_arg]
    exact Real.pi_ne_zero.symm
  rw [← map_neg, Complex.cpow_conj _ _ harg, Complex.conj_natCast]

theorem eval_map_conj (P : ℂ[X]) (x : ℂ) :
    (P.map (starRingEnd ℂ)).eval (starRingEnd ℂ x) = starRingEnd ℂ (P.eval x) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

/-- The numerator of `r(σ⁻¹, ·, -σt̄)` is the conjugate of that of `r(σ, ·, t)` when the
L-polynomials of `σ⁻¹` are the conjugates of those of `σ`. -/
theorem normalizingNumerator_inv_conj {m : ℕ} (σ : Equiv.Perm (Fin m))
    (L L' : Fin m → Fin m → ℂ[X])
    (hL : ∀ ij ∈ permutationInversions m σ,
      L' (σ ij.2) (σ ij.1) = (L ij.1 ij.2).map (starRingEnd ℂ))
    (t : Fin m → ℂ) :
    normalizingNumerator T σ⁻¹ L' (fun a => -starRingEnd ℂ (t (σ⁻¹ a))) =
      starRingEnd ℂ (normalizingNumerator T σ L t) := by
  unfold normalizingNumerator
  rw [prod_permutationInversions_inv, map_prod]
  refine Finset.prod_congr rfl fun ij hij => ?_
  have hinv : ∀ x, σ⁻¹ (σ x) = x := fun x => by simp
  simp only [hinv]
  rw [hL ij hij]
  have : (1 + -starRingEnd ℂ (t ij.2) - -starRingEnd ℂ (t ij.1)) =
      starRingEnd ℂ (1 + t ij.1 - t ij.2) := by
    simp only [map_sub, map_add, map_one]
    ring
  rw [this, spectralPoint_conj, eval_map_conj]

/-- The denominator of `r(σ⁻¹, ·, -σt̄)` is the product of the signs times the conjugate of
that of `r(σ, ·, t)` when the pair factors of `σ⁻¹` are related to those of `σ` by
conjugation, with signs on the ε-coefficients. -/
theorem normalizingDenominator_inv_conj {m : ℕ} (σ : Equiv.Perm (Fin m))
    (L L' : Fin m → Fin m → ℂ[X]) (e e' : Fin m → Fin m → ℂˣ × ℤ) (c : Fin m → Fin m → ℂ)
    (hL : ∀ ij ∈ permutationInversions m σ,
      L' (σ ij.2) (σ ij.1) = (L ij.1 ij.2).map (starRingEnd ℂ))
    (he : ∀ ij ∈ permutationInversions m σ,
      (e' (σ ij.2) (σ ij.1)).2 = (e ij.1 ij.2).2 ∧
        ((e' (σ ij.2) (σ ij.1)).1 : ℂ) = c ij.1 ij.2 * starRingEnd ℂ ((e ij.1 ij.2).1 : ℂ))
    (t : Fin m → ℂ) :
    normalizingDenominator T σ⁻¹ L' e' (fun a => -starRingEnd ℂ (t (σ⁻¹ a))) =
      (∏ ij ∈ permutationInversions m σ, c ij.1 ij.2) *
        starRingEnd ℂ (normalizingDenominator T σ L e t) := by
  unfold normalizingDenominator
  rw [prod_permutationInversions_inv, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ij hij => ?_
  have hinv : ∀ x, σ⁻¹ (σ x) = x := fun x => by simp
  simp only [hinv]
  obtain ⟨he2, he1⟩ := he ij hij
  rw [hL ij hij]
  have : (-starRingEnd ℂ (t ij.2) - -starRingEnd ℂ (t ij.1)) =
      starRingEnd ℂ (t ij.1 - t ij.2) := by
    simp only [map_sub]
    ring
  rw [this, spectralPoint_conj, eval_map_conj]
  unfold RankinSelberg.epsilonMonomial
  rw [he2, he1, spectralPoint_conj, map_mul, map_mul, map_zpow₀]
  ring

end Langlands.NormalizedIntertwining
