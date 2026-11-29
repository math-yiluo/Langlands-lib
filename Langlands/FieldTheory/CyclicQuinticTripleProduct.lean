import Langlands.FieldTheory.SolvableTwoThreeClosure
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic.Ring

/-! # The triple product in a cyclic quintic extension -/

namespace Langlands.FieldTheory

universe u v

/-- If the base field is closed under taking cube roots, the product of an element with
its first two successive conjugates in a cyclic quintic extension is surjective. -/
def CyclicQuinticTripleProductStatement : Prop :=
  ∀ (k : Type u) (L : Type v) [Field k] [Field L] [Algebra k L] [FiniteDimensional k L]
    [IsGalois k L], Module.finrank k L = 5 → (∀ a : k, ∃ r : k, r ^ 3 = a) →
    ∀ σ : L ≃ₐ[k] L, σ ≠ 1 → ∀ q : L, ∃ t : L, t * σ t * σ (σ t) = q

theorem cyclicQuinticTripleProduct : CyclicQuinticTripleProductStatement.{u, v} := by
  intro k L _ _ _ _ _ hdegree hcube σ hσ q
  by_cases hq : q = 0
  · exact ⟨0, by simp [hq]⟩
  have hgal : Nat.card (L ≃ₐ[k] L) = 5 := (IsGalois.card_aut_eq_finrank k L).trans hdegree
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hσ5 : σ ^ 5 = 1 := hgal ▸ pow_card_eq_one' (x := σ)
  let p (n : ℕ) := (σ ^ n) q
  have hp0 : p 0 = q := by simp only [p, pow_zero, AlgEquiv.one_apply]
  have hp5 : p 5 = q := by simp only [p, hσ5, AlgEquiv.one_apply]
  have hstep (n : ℕ) : σ (p n) = p (n + 1) := by
    rw [show p (n + 1) = (σ ^ (n + 1)) q from rfl, pow_succ', AlgEquiv.mul_apply]
  let P := p 0 * p 1 * p 2 * p 3 * p 4
  have hP : σ P = P := by
    change σ (p 0 * p 1 * p 2 * p 3 * p 4) = p 0 * p 1 * p 2 * p 3 * p 4
    simp only [map_mul, hstep]
    change p 1 * p 2 * p 3 * p 4 * p 5 = p 0 * p 1 * p 2 * p 3 * p 4
    rw [hp0, hp5]
    ring
  have hP0 : P ≠ 0 := by
    have hp (n : ℕ) : p n ≠ 0 := fun h => hq ((σ ^ n).injective (h.trans (map_zero _).symm))
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hp 0) (hp 1)) (hp 2)) (hp 3)) (hp 4)
  have hfixed (τ : L ≃ₐ[k] L) : τ P = P := by
    have ht : τ ∈ Subgroup.zpowers σ := mem_zpowers_of_prime_card hgal hσ
    exact smul_eq_self_of_mem_zpowers ht hP
  obtain ⟨a, ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed P).mpr hfixed
  obtain ⟨r, hr⟩ := hcube a⁻¹
  let t := algebraMap k L r * q * p 3
  refine ⟨t, ?_⟩
  calc
    t * σ t * σ (σ t) = (algebraMap k L r) ^ 3 * q * P := by
      change algebraMap k L r * q * p 3 * σ (algebraMap k L r * q * p 3) *
        σ (σ (algebraMap k L r * q * p 3)) = _
      rw [← hp0]
      simp only [map_mul, AlgEquiv.commutes, hstep]
      change algebraMap k L r * p 0 * p 3 * (algebraMap k L r * p 1 * p 4) *
        (algebraMap k L r * p 2 * p 5) = _
      rw [hp5, ← hp0]
      unfold P
      ring
    _ = P⁻¹ * q * P := by rw [← map_pow, hr, map_inv₀, ha]
    _ = q := by rw [mul_comm P⁻¹ q, mul_assoc, inv_mul_cancel₀ hP0, mul_one]

/-- Over a characteristic-zero field with an algebraically closed normal extension,
the solvable `{2,3}`-compositum has surjective power maps of positive exponent
at most four, by splitting the corresponding binomials. -/
theorem solvableTwoThreeClosure_exists_pow_eq (k : Type u) (Ω : Type v) [Field k] [Field Ω]
    [Algebra k Ω] [CharZero k] [IsAlgClosed Ω] [Normal k Ω]
    (a : ↥(solvableTwoThreeClosure : IntermediateField k Ω)) {n : ℕ} (hn : 0 < n)
    (hle : n ≤ 4) : ∃ r : ↥(solvableTwoThreeClosure : IntermediateField k Ω), r ^ n = a := by
  open Polynomial in
  let f := X ^ n - C a
  have hs : f.Splits := solvableTwoThreeClosureSplits k Ω f (by
    simpa only [f, natDegree_X_pow_sub_C] using hle)
  have hdeg : f.degree ≠ 0 := by
    rw [show f = X ^ n - C a from rfl, degree_X_pow_sub_C hn]
    exact_mod_cast hn.ne'
  obtain ⟨r, hr⟩ := hs.exists_eval_eq_zero hdeg
  refine ⟨r, sub_eq_zero.mp ?_⟩
  simpa only [f, eval_sub, eval_pow, eval_X, eval_C] using hr

end Langlands.FieldTheory
