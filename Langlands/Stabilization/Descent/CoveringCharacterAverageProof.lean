import Langlands.Stabilization.Descent.CoveringCharacterAverage
import Mathlib.GroupTheory.GroupAction.Quotient

/-! # Proof of character projection and subtraction in MW VII.4.6 -/

namespace Langlands.Stabilization.Descent

open scoped Classical

universe u v w z

namespace CoveringAverage

/-- Inverting representatives turns right translation into the left action
on the quotient. A character trivial on `N` ignores the choice of lift. -/
private lemma translate {H : Type*} [Group H] {N : Subgroup H} (r : H ⧸ N → H)
    (hr : ∀ x, (↑((r x)⁻¹) : H ⧸ N) = x)
    (χ : H →* ℂˣ) (hN : N ≤ χ.ker) (h : H) (x : H ⧸ N) :
    (χ (r (h • x)) : ℂ)⁻¹ = (χ h : ℂ) * (χ (r x) : ℂ)⁻¹ := by
  have he : (↑((r (h • x))⁻¹) : H ⧸ N) = ↑(h * (r x)⁻¹) := by
    change (↑((r (h • x))⁻¹) : H ⧸ N) = h • (↑((r x)⁻¹) : H ⧸ N)
    rw [hr, hr]
  have hm := MonoidHom.mem_ker.mp (hN (QuotientGroup.eq.mp he))
  rw [map_mul, map_inv, inv_mul_eq_one] at hm
  rw [map_inv, map_mul, map_inv] at hm
  simpa only [Units.val_inv_eq_inv_val, Units.val_mul] using congrArg Units.val hm

private lemma trivial_of_fixed {c : ℂˣ} {s : ℂ} (hs : s ≠ 0)
    (h : (c : ℂ) * s = s) : c = 1 := by
  apply Units.ext
  exact mul_right_cancel₀ hs (h.trans (one_mul s).symm)

private lemma mean_const {X : Type*} [Fintype X] [Nonempty X] (a : ℂ) :
    (Fintype.card X : ℂ)⁻¹ * ∑ _ : X, a = a := by
  have h : (Fintype.card X : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos (α := X)).ne'
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ h]

end CoveringAverage

open CoveringAverage

/-- Averaging evaluations on conjugate compacts selects precisely the
trivial characters and commutes with weighted subtraction. -/
theorem coveringCharacterAverage : CoveringCharacterAverageStatement.{u, v, w, z} := by
  intro G _ R V H K fac N _ r hr D _ ω hR hK hN E _ _ π f hf A _ _ T hV hH L m
  let C (d : D) (h : H) := L d (T d h f)
  have change_compact (d : D) (h : H) :
      C d h = (ω d h.val : ℂ)⁻¹ * C d 1 := by
    unfold C
    rw [hH d h, map_smul, smul_eq_mul]
  have projection (d : D) : m⁻¹ * ∑ x, C d (r x) =
      if ω d = 1 then C d 1 else 0 := by
    split
    · rename_i e
      have hconst (x : H ⧸ N) : C d (r x) = C d 1 := by
        rw [change_compact, e, MonoidHom.one_apply, Units.val_one, inv_one, one_mul]
      simp_rw [hconst]
      exact mean_const _
    · rename_i e
      suffices hs : ∑ x, C d (r x) = 0 by rw [hs, mul_zero]
      by_contra hs
      apply e
      have hv (v : V) : ω d v.val = 1 := by
        apply trivial_of_fixed hs
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have eq := hV d v (r x) f
        rw [hf] at eq
        exact (show C d (r x) = (ω d v.val : ℂ) * C d (r x) by
          simpa only [C, map_smul, smul_eq_mul] using congrArg (L d) eq).symm
      have hh (h : H) : ω d h.val = 1 := by
        apply trivial_of_fixed hs
        rw [Finset.mul_sum]
        refine Fintype.sum_equiv (MulAction.toPerm h) _ _ fun x => ?_
        change (ω d h.val : ℂ) * C d (r x) = C d (r (h • x))
        have e' : (ω d (r (h • x)).val : ℂ)⁻¹ =
            (ω d h.val : ℂ) * (ω d (r x).val : ℂ)⁻¹ :=
          translate r hr ((ω d).comp H.subtype) (hN d) h x
        rw [change_compact d (r x), change_compact d (r (h • x)), e', mul_assoc]
      apply MonoidHom.ext
      intro g
      obtain ⟨a, v, h, k, rfl⟩ := fac g
      rw [map_mul, map_mul, map_mul, MonoidHom.mem_ker.mp (hR d a.property),
        hv v, hh h, MonoidHom.mem_ker.mp (hK d k.property), one_mul, one_mul, one_mul]
      rfl
  refine ⟨projection, ?_⟩
  intro i B b hb
  have hsum : m⁻¹ * (∑ x, ∑ d, i d * C d (r x)) =
      ∑ d ∈ Finset.univ.filter (fun d => ω d = 1), i d * C d 1 := by
    rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.mul_sum, mul_left_comm, projection d]
    split <;> simp
  change m⁻¹ * (∑ x, B (r x)) -
    (∑ d ∈ Finset.univ.filter (fun d => ω d = 1), i d * C d 1) = b
  rw [← hsum, ← mul_sub, ← Finset.sum_sub_distrib]
  have hconst (x : H ⧸ N) : B (r x) - ∑ d, i d * C d (r x) = b := hb (r x)
  simp_rw [hconst]
  exact mean_const _

end Langlands.Stabilization.Descent
