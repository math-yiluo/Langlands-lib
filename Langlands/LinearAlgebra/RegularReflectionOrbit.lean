import Langlands.LinearAlgebra.ReflectionOrbitSigns
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.OrderOfElement

/-! # Regular orbits of complex reflections with real coordinates -/

set_option autoImplicit false
noncomputable section

namespace Langlands

variable {E : Type*} [AddCommGroup E] [Module ℂ E] {W : Subgroup (E ≃ₗ[ℂ] E)}

/-- At the regular point `x`, the displacement of each orbit point by `t`
is a real multiple of `t x - x`. On arbitrary vectors the multiple may be complex. -/
structure RegularReflectionOrbit (S : Set W) (x : E) : Prop where
  generate : Subgroup.closure S = ⊤
  square : ∀ t ∈ S, t * t = 1
  stable : ∀ s ∈ S, ∀ t ∈ S, s * t * s ∈ S
  regular : ∀ t ∈ S, t.val x - x ≠ 0
  rankOne : ∀ t ∈ S, ∀ y, ∃ z : ℂ, t.val y - y = z • (t.val x - x)
  real : ∀ t ∈ S, ∀ w : W, ∃ r : ℝ, t.val (w.val x) - w.val x = r • (t.val x - x)

namespace RegularReflectionOrbit
variable {S : Set W} {x : E} (H : RegularReflectionOrbit S x) {s t : W}

private theorem mul_apply (t s : W) (y : E) : (t * s).val y = t.val (s.val y) := rfl

private theorem fixed_of_fixed_sub [Finite W] (w : W) (y : E)
    (h : w.val (w.val y - y) = w.val y - y) : w.val y = y := by
  have hp (n : ℕ) : (w ^ n).val y = y + n • (w.val y - y) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply, ih, map_add, map_nsmul, h, succ_nsmul]
      abel
  obtain ⟨n, hn, he⟩ := (isOfFinOrder_of_finite w).exists_pow_eq_one
  specialize hp n
  rw [he] at hp
  change y = y + _ at hp
  have hz : (n : ℂ) • (w.val y - y) = 0 := by
    rw [Nat.cast_smul_eq_nsmul]
    exact (left_eq_add.mp hp)
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (by exact_mod_cast hn.ne'))

include H

private theorem sq (hs : s ∈ S) (y : E) : s.val (s.val y) = y := by
  rw [← mul_apply, H.square s hs]
  rfl

private theorem sep [Finite W] (ht : t ∈ S) (hs : s ∈ S)
    (h : t.val (s.val x) - s.val x = -(t.val x - x))
    (k : s.val (t.val x) - t.val x = -(s.val x - x)) : t = s := by
  have he : t.val x = s.val x := by
    have H₁ : (t * s).val x - x = s.val x - t.val x := by rw [mul_apply, sub_eq_iff_eq_add.mp h]; abel
    have H₂ := fixed_of_fixed_sub (t * s) x (by
      rw [H₁, mul_apply, map_sub, H.sq hs, sub_eq_iff_eq_add.mp k, map_sub,
        map_add, map_neg, map_sub, H.sq ht, sub_eq_iff_eq_add.mp h]
      abel)
    exact (sub_eq_zero.mp (H₁.symm.trans (sub_eq_zero.mpr H₂))).symm
  apply Subtype.ext
  apply LinearEquiv.ext
  intro y
  obtain ⟨a, ha⟩ := H.rankOne s hs y
  obtain ⟨b, hb⟩ := H.rankOne t ht (s.val y)
  have he' : (t * s).val y - y = (b + a) • (s.val x - x) := by
    rw [mul_apply, add_smul, ← ha, ← he, ← hb]
    abel
  have hfix := fixed_of_fixed_sub (t * s) y (by
    rw [he', mul_apply, map_smul, map_smul, map_sub, H.sq hs, map_sub, ← he, H.sq ht, he])
  rw [mul_apply] at hfix
  exact t.val.injective ((H.sq ht y).trans hfix.symm)

private theorem table [Finite W] : ∃ f : W → W → ℝ, ReflectionOrbitSigns S f ∧
    ∀ t ∈ S, ∀ w : W, t.val (w.val x) - w.val x = f t w • (t.val x - x) := by
  classical
  let f (t w : W) := if ht : t ∈ S then (H.real t ht w).choose else 0
  have hf (t) (ht : t ∈ S) (w : W) : t.val (w.val x) - w.val x = f t w • (t.val x - x) := by
    simpa [f, ht] using (H.real t ht w).choose_spec
  have hd (t) (ht : t ∈ S) : f t t = -1 := by
    apply smul_left_injective ℝ (H.regular t ht)
    dsimp only
    rw [← hf t ht, H.sq ht, neg_one_smul, neg_sub]
  refine ⟨f, ⟨H.generate, H.square, H.stable, ?_, hd, ?_, ?_, ?_⟩, hf⟩
  · intro t ht
    apply smul_left_injective ℝ (H.regular t ht)
    dsimp only
    rw [← hf t ht, one_smul]
    rfl
  · intro t ht s hs w
    apply smul_left_injective ℝ (H.regular t ht)
    dsimp only
    rw [← hf t ht, mul_apply, add_smul, mul_comm, mul_smul, sub_smul, one_smul,
      ← hf t ht, ← hf t ht, sub_eq_iff_eq_add.mp (hf s hs w), map_add]
    simp only [← Complex.coe_smul, map_smul, map_sub, smul_sub]
    abel
  · intro t ht s hs w
    apply smul_left_injective ℝ (H.regular t ht)
    dsimp only
    apply s.val.injective
    rw [mul_smul, ← hf t ht, ← hf t ht, mul_apply, ← Complex.coe_smul, map_smul, Complex.coe_smul, map_sub, H.sq hs,
      map_sub, H.sq hs]
    exact (hf _ (H.stable s hs t ht) w).symm
  · intro t ht s hs he
    apply H.sep ht hs
    · rw [hf t ht, he, hd s hs, neg_one_smul]
    · rw [hf s hs, ← he, hd t ht, neg_one_smul]

/-- Distinct group elements give distinct orbit points. -/
theorem injective [Finite W] : Function.Injective fun w : W => w.val x := by
  classical
  let := Fintype.ofFinite W
  obtain ⟨f, h, hf⟩ := H.table
  intro t s he
  have hfix : (t⁻¹ * s).val x = x := by
    change t.val.symm (s.val x) = x
    rw [← show t.val x = s.val x from he, LinearEquiv.symm_apply_apply]
  apply inv_mul_eq_one.mp
  apply h.eq_one_of_positive
  intro u hu
  have hi : f u (t⁻¹ * s) = 1 := by
    apply smul_left_injective ℝ (H.regular u hu)
    dsimp only
    rw [← hf u hu, hfix, one_smul]
  rw [hi]
  exact zero_lt_one

end RegularReflectionOrbit
end Langlands
