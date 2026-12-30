import Langlands.Stabilization.Local.Archimedean.RationalNormalization

/-! # Partial normalization of real intertwining operators (MW IX.5.1)

The recurrence factors each real-root contribution without cancelling gamma values.
Only the passage to the rational factor requires nonvanishing of the product `rho`.
-/

noncomputable section

open Complex Real

namespace Langlands.Stabilization.Local.Archimedean

universe u w

/-- The shift formula also holds for totalized values at negative integers. -/
theorem gammaZero_add_one {s : ℂ} (hs : s ≠ 0) :
    gammaZero (s + 1) = 2 * π / s * (gammaZero s)⁻¹ := by
  have h2 : s + 1 + 1 = s + 2 := by ring
  rw [gammaZero, gammaZero, h2, Gammaℝ_add_two hs, inv_div]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-- The parity parameter `N` of the real root determines whether a rational factor remains. -/
theorem realRootFactor_eq {N : ℕ} (hN : N ≤ 1) {s : ℂ} (hs : s ≠ 0) :
    realRootFactor N s = realRootRho N s * (2 * π / s) ^ N := by
  interval_cases N
  · simp [realRootFactor, realRootRho, gammaZero]
  · have h := gammaZero_add_one hs
    simp only [realRootFactor, realRootRho, gammaZero, Nat.cast_one, pow_one] at h ⊢
    rw [h, zpow_neg_one, mul_comm]

/-- Away from the nonpositive integers, both gamma values are nonzero. -/
theorem gammaZero_ne_zero {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) : gammaZero s ≠ 0 := by
  refine div_ne_zero ?_ ?_
  · intro h
    obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp h
    exact hs (2 * n) (by push_cast; exact hn)
  · intro h
    obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp h
    exact hs (2 * n + 1) (by
      rw [eq_sub_iff_add_eq.mpr hn]
      push_cast
      ring)

/-- Cancelling `rho` leaves one factor per complex orbit and one per real root with `N = 1`.
No complex-orbit value needs to be nonzero. -/
theorem rationalFactor_eq {V : Type u} [AddCommGroup V] [Module ℂ V]
    (D : NormalizationData V) (l : V)
    (h : ∀ (α : D.RealRoot) (n : ℕ), D.realValue α l ≠ -(n : ℂ)) :
    D.rationalFactor l = (∏ β, 2 * π / D.complexValue β l) *
      ∏ α, (2 * π / D.realValue α l) ^ D.N α := by
  have hne : ∀ α, D.realValue α l ≠ 0 := fun α h0 => h α 0 (by rw [h0]; simp)
  have hrho : D.rho l ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun α _ => zpow_ne_zero _ (gammaZero_ne_zero (h α))
  have hfac : ∏ α, realRootFactor (D.N α) (D.realValue α l) =
      D.rho l * ∏ α, (2 * π / D.realValue α l) ^ D.N α := by
    rw [NormalizationData.rho, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun α _ => realRootFactor_eq (D.N_le_one α) (hne α)
  rw [NormalizationData.rationalFactor, NormalizationData.factor, hfac]
  simp only [complexRootFactor]
  rw [mul_left_comm, inv_mul_cancel_left₀ hrho]

/-- Recover the partial normalization by rescaling the normalized family wherever
its full normalizing factor is nonzero. -/
theorem partialNormalization_eq {V : Type u} [AddCommGroup V] [Module ℂ V]
    (D : NormalizationData V) {W : Type w} [AddCommGroup W] [Module ℂ W] (J : V → W) (l : V)
    (h : D.factor l ≠ 0) :
    D.partialNormalization J l = D.rationalFactor l • D.normalization J l := by
  rw [NormalizationData.partialNormalization, NormalizationData.normalization,
    NormalizationData.rationalFactor, smul_smul, mul_assoc, mul_inv_cancel₀ h, mul_one]

/-- The four pointwise identities of MW IX.5.1. -/
theorem rationalNormalization : RationalNormalizationStatement.{u, w} :=
  ⟨fun _ hs => gammaZero_add_one hs, fun _ hN _ hs => realRootFactor_eq hN hs,
    fun D l h => rationalFactor_eq D l h, fun D _ _ _ J l h => partialNormalization_eq D J l h⟩

end Langlands.Stabilization.Local.Archimedean
