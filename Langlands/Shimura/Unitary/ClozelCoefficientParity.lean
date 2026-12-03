import Langlands.Representation.Archimedean.RelativeCohomologyScalarAction
import Mathlib.Algebra.Ring.Parity

/-! # The real scalar parity for Clozel's normalized coefficient system -/

noncomputable section

namespace Langlands.Shimura

open Langlands.Archimedean HarishChandraPair

/-- The multiplier exponent for coefficients of scalar weight `w` when the
automorphic scalar character has real exponent `e`. -/
def clozelCoefficientMultiplierExponent (e : ℕ) (w : ℤ) : ℤ :=
  -(((e : ℤ) + w) / 2)

theorem clozelCoefficientMultiplierExponent_correct {e : ℕ} {w : ℤ}
    (h : Even ((e : ℤ) + w)) :
    w + 2 * clozelCoefficientMultiplierExponent e w = -(e : ℤ) := by
  obtain ⟨c, hc⟩ := h
  unfold clozelCoefficientMultiplierExponent
  omega

theorem clozelCoefficientScalar_twist {e : ℕ} {w : ℤ}
    (h : Even ((e : ℤ) + w)) (t : ℂˣ) :
    t ^ w * (t ^ 2) ^ clozelCoefficientMultiplierExponent e w = t ^ (-(e : ℤ)) := by
  rw [← zpow_natCast t 2, ← zpow_mul, ← zpow_add]
  exact congrArg (fun a : ℤ => t ^ a) (clozelCoefficientMultiplierExponent_correct h)

section Cohomology

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L V W : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (P : HarishChandraPair K L)
  (ρ : Representation ℂ K V) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)
  (σ : Representation ℂ K W) (ξ : L →ₗ⁅ℂ⁆ Module.End ℂ W)

/-- When the real scalar sign acts by its parity on both coefficients, nonzero
relative cohomology makes their total exponent even. -/
theorem even_clozelCoefficientWeight_of_tensorCohomology
    (q e : ℕ) (w : ℤ) (k : K) (hk : ∀ x : L, P.ad k x = x)
    (hρ : ∀ v, ρ k v = ((-1 : ℂ) ^ e) • v)
    (hσ : ∀ v, σ k v = ((-1 : ℂ) ^ w) • v)
    (h : Nontrivial (P.tensorCohomology ρ π σ ξ q)) :
    Even ((e : ℤ) + w) := by
  have hsign := P.scalar_mul_eq_one_of_nontrivial_tensorCohomology ρ π
    k hk ((-1 : ℂ) ^ e) hρ σ ξ ((-1 : ℂ) ^ w) hσ q h
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), neg_one_zpow_eq_ite] at hsign
  by_contra hn
  norm_num [hn] at hsign

end Cohomology

end Langlands.Shimura
