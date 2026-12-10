import Langlands.Representation.RealReductive.CartanConjugationParameters
import Langlands.Representation.RealReductive.CompactCartanWeightPairing

/-! # Norms of shifted weights on a compact Cartan -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G) {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

/-- The squared norm of the imaginary part of a weight under the dual trace form. -/
def compactCartanWeightNormSq (h𝔱 : R.IsCompactCartan 𝔱) (lam : 𝔱 →ₗ[ℝ] ℂ) : ℝ :=
  R.compactCartanWeightPairing 𝔱 h𝔱 lam lam

/-- Conjugation preserving the compact Cartan preserves the squared weight norm. -/
theorem compactCartanWeightNormSq_cartanConjForms (h𝔱 : R.IsCompactCartan 𝔱)
    {n : G} (hn : R.conjSubalgebra n 𝔱 = 𝔱) (lam : 𝔱 →ₗ[ℝ] ℂ) :
    R.compactCartanWeightNormSq h𝔱 (R.cartanConjForms hn lam) =
      R.compactCartanWeightNormSq h𝔱 lam := by
  simp only [compactCartanWeightNormSq, R.compactCartanWeightPairing_eq_rootPairing]
  exact R.rootPairing_cartanConjForms hn h𝔱.2 lam lam

/-- If the inverse Weyl transport of a weight is `−mu` plus a nonnegative
sum of positive roots, its shift of the transported `lam + mu` has the
squared norm of `lam` only for the transported weight `−mu`. -/
theorem eq_of_compactCartanWeightNormSq_shift_eq (h𝔱 : R.IsCompactCartan 𝔱)
    {n : G} (hn : R.conjSubalgebra n 𝔱 = 𝔱) {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
    (hΔ : R.IsPositiveSystem 𝔱 Δ) {lam mu wt tau : 𝔱 →ₗ[ℝ] ℂ}
    (hlam : R.IsDominant 𝔱 Δ lam) {s : Finset (𝔱 →ₗ[ℝ] ℂ)} (hs : (s : Set _) ⊆ Δ)
    {c : (𝔱 →ₗ[ℝ] ℂ) → ℝ} (hc : ∀ α ∈ s, 0 ≤ c α)
    (htau : tau = ∑ α ∈ s, c α • α)
    (hwt : (R.cartanConjForms hn).symm wt = -mu + tau)
    (heq : R.compactCartanWeightNormSq h𝔱 (R.cartanConjForms hn (lam + mu) + wt) =
      R.compactCartanWeightNormSq h𝔱 lam) :
    wt = R.cartanConjForms hn (-mu) := by
  let e := R.cartanConjForms hn
  have hform : e (lam + tau) = e (lam + mu) + wt := by
    rw [← e.apply_symm_apply wt, ← map_add, hwt]
    abel
  have hnorm : R.compactCartanWeightNormSq h𝔱 (lam + tau) =
      R.compactCartanWeightNormSq h𝔱 lam := by
    rw [← R.compactCartanWeightNormSq_cartanConjForms h𝔱 hn (lam + tau), hform]
    exact heq
  have hzero : tau = 0 := by
    by_contra hne
    exact (R.compactCartanWeightPairing_self_lt_add_positiveRoots 𝔱 h𝔱
      hΔ hlam hs hc htau hne).ne hnorm.symm
  apply e.symm.injective
  rw [hwt, hzero, add_zero, e.symm_apply_apply]

end Langlands.RealReductive.RealReductiveGroup
