import Langlands.Representation.RealReductive.OrderedRootWallsStatement
import Mathlib.Data.Fintype.Sort
import Mathlib.Algebra.CharZero.Infinite

open Module
set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

variable {V : Type u} [AddCommGroup V] [Module ℝ V] {ι : Type v} [Fintype ι]

private theorem distinct_slopes (a : ι → V) (f : Dual ℝ V) (hf : ∀ i, 0 < f (a i))
    (hr : ∀ i j (r : ℝ), 0 < r → a i = r • a j → i = j) :
    ∃ g : Dual ℝ V, Function.Injective (fun i => g (a i) / f (a i)) := by
  let b := fun i => (f (a i))⁻¹ • a i
  have hb : Function.Injective b := by
    intro i j h
    apply hr i j (f (a i) * (f (a j))⁻¹) (mul_pos (hf i) (inv_pos.mpr (hf j)))
    rw [mul_smul, ← show b j = (f (a j))⁻¹ • a j from rfl, ← h]
    exact (smul_inv_smul₀ (hf i).ne' (a i)).symm
  let I := {p : ι × ι // p.1 ≠ p.2}
  obtain ⟨g, hg⟩ := exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun p : I => b p.val.1 - b p.val.2) (fun p => sub_ne_zero.mpr (hb.ne p.property))
  refine ⟨g, fun i j he => ?_⟩
  by_contra hn
  apply hg ⟨(i, j), hn⟩
  change g (b i - b j) = 0
  rw [map_sub, sub_eq_zero]
  simpa only [b, map_smul, smul_eq_mul, div_eq_inv_mul] using he

private theorem chambers {n : ℕ} (a : Fin n → V) (f : Dual ℝ V) (hf : ∀ i, 0 < f (a i))
    (d : Fin n → Dual ℝ V) (hp : ∀ i j, 0 < d i (a j) ↔ i < j)
    (hm : ∀ i j, d i (a j) < 0 ↔ j < i) :
    ∃ c : ℕ → Dual ℝ V, c 0 = f ∧ (∀ k j, 0 < c k (a j) ↔ k ≤ j.val) ∧
      ∀ k j, c k (a j) < 0 ↔ j.val < k := by
  have h (k : ℕ) : ∃ t : Dual ℝ V, (k = 0 → t = f) ∧
      ∀ j, (0 < t (a j) ↔ k ≤ j.val) ∧ (t (a j) < 0 ↔ j.val < k) := by
    cases k with
    | zero => exact ⟨f, fun _ => rfl, fun j => by simp [hf j, not_lt.mpr (hf j).le]⟩
    | succ k =>
      by_cases hk : k + 1 < n
      · let i : Fin n := ⟨k, by omega⟩
        let l : Fin n := ⟨k+1, hk⟩
        refine ⟨d i + d l, by simp, fun j => ?_⟩
        rw [LinearMap.add_apply]
        by_cases hj : k+1 ≤ j.val
        · have e := (hp i j).mpr (show k < j.val by omega)
          have e' := le_of_not_gt (mt (hm l j).mp (not_lt.mpr (show l ≤ j from hj)))
          have e'' := add_pos_of_pos_of_nonneg e e'
          exact ⟨iff_of_true e'' hj, iff_of_false (not_lt.mpr e''.le) (not_lt.mpr hj)⟩
        · have e := (hm l j).mpr (show j.val < k+1 by omega)
          have e' := le_of_not_gt (mt (hp i j).mp (not_lt.mpr (show j ≤ i from
            (show j.val ≤ k by omega))))
          have e'' := add_neg_of_nonpos_of_neg e' e
          exact ⟨iff_of_false (not_lt.mpr e''.le) hj, iff_of_true e'' (lt_of_not_ge hj)⟩
      · refine ⟨-f, by simp, fun j => ?_⟩
        have e : j.val < k+1 := by omega
        rw [LinearMap.neg_apply]
        exact ⟨iff_of_false (not_lt.mpr (neg_nonpos.mpr (hf j).le)) (not_le.mpr e),
          iff_of_true (neg_lt_zero.mpr (hf j)) e⟩
  choose c hc hsign using h
  exact ⟨c, hc 0 rfl, fun k j => (hsign k j).1, fun k j => (hsign k j).2⟩

/-- Order the positive rays by the values of a generic functional on their
normalizations in the affine hyperplane where the original functional is one. -/
theorem orderedRootWalls (V : Type u) [AddCommGroup V] [Module ℝ V] (ι : Type v) [Fintype ι] :
    OrderedRootWallsStatement V ι := by
  classical
  intro a f hf hr
  obtain ⟨g, hg⟩ := distinct_slopes a f hf hr
  let r := fun i => g (a i) / f (a i)
  let : LinearOrder ι := LinearOrder.lift' r hg
  let e := monoEquivOfFin ι rfl
  have he (i j) : r (e i) < r (e j) ↔ i < j := e.lt_iff_lt
  let d := fun i => g - r (e i) • f
  have hp (i j) : 0 < d i (a (e j)) ↔ i < j := by
    rw [← he, show r (e j) = g (a (e j)) / f (a (e j)) from rfl, lt_div_iff₀ (hf _)]
    exact sub_pos
  have hm (i j) : d i (a (e j)) < 0 ↔ j < i := by
    rw [← he, show r (e j) = g (a (e j)) / f (a (e j)) from rfl, div_lt_iff₀ (hf _)]
    exact sub_neg
  obtain ⟨c, hc, hcp, hcm⟩ := chambers (a ∘ e) f (fun i => hf _) d hp hm
  refine ⟨⟨e.toEquiv, c, d, hc, hcp, hcm, hp, hm, fun i => ?_⟩⟩
  exact le_antisymm (le_of_not_gt (mt (hp i i).mp (lt_irrefl _)))
    (le_of_not_gt (mt (hm i i).mp (lt_irrefl _)))

end Langlands.RealReductive
