import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Common zeros of quadratic forms over a field with square roots -/

namespace Langlands.QuadraticForms

universe u v

/-- A family of `r` quadratic forms has a nonzero common zero if the dimension exceeds
`1 + ⋯ + r` and every element of the ground field has a square root. -/
def QuadraticFormCommonZeroStatement : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k], (∀ a : k, ∃ t : k, t ^ 2 = a) →
    ∀ (r : ℕ) (V : Type v) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (Q : Fin r → QuadraticForm k V),
      (∑ i ∈ Finset.range r, (i + 1)) < Module.finrank k V →
        ∃ x : V, x ≠ 0 ∧ ∀ i, Q i x = 0

theorem quadraticFormCommonZero : QuadraticFormCommonZeroStatement.{u, v} := by
  intro k _ _ hsquare r
  induction r with
  | zero =>
      intro V _ _ _ Q hdim
      have : 0 < Module.finrank k V := by simpa only [Finset.range_zero, Finset.sum_empty] using hdim
      obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp this
      exact ⟨x, hx, fun i => Fin.elim0 i⟩
  | succ r ih =>
      intro V _ _ _ Q hdim
      rw [Finset.sum_range_succ] at hdim
      obtain ⟨x, hx, hQx⟩ := ih V (fun i => Q i.castSucc) (by omega)
      by_cases hlast : Q (Fin.last r) x = 0
      · exact ⟨x, hx, Fin.lastCases hlast hQx⟩
      · let f : V →ₗ[k] (Fin (r + 1) → k) := LinearMap.pi fun i => (Q i).polarBilin x
        let W := f.ker
        have hker := f.finrank_range_add_finrank_ker
        have hrange : Module.finrank k f.range ≤ r + 1 := by
          simpa only [Module.finrank_pi, Fintype.card_fin] using Submodule.finrank_le f.range
        obtain ⟨y, hy, hQy⟩ := ih W (fun i => (Q i.castSucc).comp W.subtype) (by
          change (∑ i ∈ Finset.range r, (i + 1)) < Module.finrank k f.ker
          omega)
        have horth {z : V} (hz : z ∈ W) (i : Fin (r + 1)) : (Q i).polarBilin x z = 0 :=
          congrFun (LinearMap.mem_ker.mp hz) i
        have hxW : x ∉ W := by
          intro hx'
          have hp := horth hx' (Fin.last r)
          rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_nsmul,
            ← two_mul] at hp
          exact hlast ((mul_eq_zero.mp hp).resolve_left (by norm_num))
        obtain ⟨t, ht⟩ := hsquare (-(Q (Fin.last r) y) / Q (Fin.last r) x)
        have hne : t • x + (y : V) ≠ 0 := by
          intro hz
          rcases eq_or_ne t 0 with rfl | ht0
          · apply hy
            apply Subtype.ext
            change (y : V) = 0
            simpa only [zero_smul, zero_add] using hz
          · have hs : t • x ∈ W := by
              rw [eq_neg_of_add_eq_zero_left hz]
              exact W.neg_mem y.2
            have hxs := W.smul_mem t⁻¹ hs
            rw [smul_smul, inv_mul_cancel₀ ht0, one_smul] at hxs
            exact hxW hxs
        have hnormalize (i : Fin (r + 1)) :
            Q i (t • x + (y : V)) = t ^ 2 * Q i x + Q i y := by
          rw [QuadraticMap.map_add (Q i), (Q i).map_smul, ← pow_two,
            QuadraticMap.polar_smul_left, ← QuadraticMap.polarBilin_apply_apply,
            horth y.2 i, smul_zero, add_zero, smul_eq_mul]
        refine ⟨t • x + (y : V), hne, fun i => Fin.lastCases ?_ (fun j => ?_) i⟩
        · rw [hnormalize, ht, div_mul_cancel₀ _ hlast, neg_add_cancel]
        · rw [hnormalize, hQx j, show Q j.castSucc y = 0 from hQy j, mul_zero, add_zero]

end Langlands.QuadraticForms
