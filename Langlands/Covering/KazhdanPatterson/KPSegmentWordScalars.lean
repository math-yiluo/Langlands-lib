import Langlands.Covering.KazhdanPatterson.KPSegmentAdjacentSort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Central scalar products for segment words -/

namespace Langlands.KazhdanPatterson

open scoped BigOperators

universe uG uV

variable {G : Type uG} [Group G] {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {m : ℕ}

private theorem action_pow_of_scalar (ρ : Representation ℂ G V) (z : G) (a : ℂ)
    (ha : ∀ v, ρ z v = a • v) (k : ℕ) (v : V) :
    ρ (z ^ k) v = a ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, ha, ih, smul_smul, pow_succ']

/-- Multiply central elements with prescribed natural-number weights. -/
def centralWordTest (z : Fin m → Subgroup.center G) (weight : Fin m → ℕ) :
    Subgroup.center G := (List.ofFn fun i => z i ^ weight i).prod

/-- The central test acts by the corresponding product of powers of the
individual scalar actions. -/
theorem centralWordTest_action (ρ : Representation ℂ G V)
    (z : Fin m → Subgroup.center G) (weight : Fin m → ℕ) (a : Fin m → ℂ)
    (ha : ∀ i v, ρ (z i : G) v = a i • v) (v : V) :
    ρ (centralWordTest z weight : G) v = (∏ i, a i ^ weight i) • v := by
  unfold centralWordTest
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, Subgroup.coe_mul, Subgroup.coe_pow,
      map_mul, Module.End.mul_apply, action_pow_of_scalar ρ _ _ (ha 0),
      ih (fun i => z i.succ) (fun i => weight i.succ) (fun i => a i.succ) (fun i => ha i.succ),
      smul_smul]

/-- When the block scalars progress geometrically, equality of the product
scalars is equivalent to equality of the weighted label sums. -/
theorem geometricWordScalar_eq_iff (a : ℂ) (ha : a ≠ 0) (b : ℝ) (hb : 0 < b) (hb₁ : b < 1)
    (weight : Fin m → ℕ) (v w : Equiv.Perm (Fin m)) :
    (∏ i, (a * (b : ℂ) ^ (v i).val) ^ weight i) =
      (∏ i, (a * (b : ℂ) ^ (w i).val) ^ weight i) ↔
      ∑ i, (v i).val * weight i = ∑ i, (w i).val * weight i := by
  have h (u : Equiv.Perm (Fin m)) :
      (∏ i, (a * (b : ℂ) ^ (u i).val) ^ weight i) =
        a ^ (∑ i, weight i) * (b : ℂ) ^ (∑ i, (u i).val * weight i) := by
    simp only [mul_pow, ← pow_mul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [h v, h w, mul_right_inj' (pow_ne_zero _ ha)]
  constructor
  · intro he
    apply (pow_right_strictAnti₀ hb hb₁).injective
    exact Complex.ofReal_injective (by simpa only [Complex.ofReal_pow] using he)
  · rintro he
    rw [he]

end Langlands.KazhdanPatterson
