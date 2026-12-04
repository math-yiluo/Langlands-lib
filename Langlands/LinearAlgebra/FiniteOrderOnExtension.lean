import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.GroupTheory.OrderOfElement

/-!
# A finite-order endomorphism trivial on the ends of an exact sequence

If an endomorphism of the middle term acts as the identity on the ends, its difference
from the identity is square-zero. In characteristic zero such an endomorphism has finite
order only if it is the identity.
-/

namespace LinearMap

section Rank

variable {E A B C : Type*} [Field E]
  [AddCommGroup A] [Module E A] [AddCommGroup B] [Module E B] [AddCommGroup C] [Module E C]

/-- Rank is additive in a short exact sequence of finite-dimensional vector spaces. -/
theorem finrank_eq_add_of_exact {f : A →ₗ[E] B} {g : B →ₗ[E] C}
    [Module.Finite E B] (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : Function.Exact f g) : Module.finrank E B = Module.finrank E A + Module.finrank E C := by
  have hrange : Module.finrank E (LinearMap.range f) = Module.finrank E A :=
    (LinearEquiv.ofInjective f hf).finrank_eq.symm
  rw [← g.finrank_range_add_finrank_ker, LinearMap.exact_iff.mp hex,
    hrange, LinearMap.range_eq_top.mpr hg, finrank_top, Nat.add_comm]

end Rank

variable {E A B C : Type*} [Field E] [CharZero E]
  [AddCommGroup A] [Module E A] [AddCommGroup B] [Module E B] [AddCommGroup C] [Module E C]

/-- In an exact sequence `A → B → C`, an endomorphism of `B` of finite order compatible
with the identity maps of `A` and `C` is the identity. -/
theorem eq_one_of_isOfFinOrder_of_exact {f : A →ₗ[E] B} {g : B →ₗ[E] C}
    (hex : Function.Exact f g) {a : Module.End E B} (ha : IsOfFinOrder a)
    (hf : ∀ x, a (f x) = f x) (hg : ∀ y, g (a y) = g y) : a = 1 := by
  let d : Module.End E B := a - 1
  have hd (y : B) : d y = a y - y := rfl
  have hfix (y : B) : a (d y) = d y := by
    have hker : g (d y) = 0 := by rw [hd, map_sub, hg, sub_self]
    obtain ⟨x, hx⟩ := (hex (d y)).1 hker
    rw [← hx, hf]
  have hpow (n : ℕ) (y : B) : (a ^ n) y = y + n • d y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_add, map_nsmul, hfix, succ_nsmul]
      have hstep : a y = y + d y := by rw [hd]; abel
      rw [hstep, add_right_comm, add_assoc]
  obtain ⟨n, hn, h⟩ := ha.exists_pow_eq_one
  ext y
  have hny := hpow n y
  rw [h, Module.End.one_apply] at hny
  have hd0 : n • d y = 0 := add_left_cancel (hny.symm.trans (add_zero y).symm)
  rw [← Nat.cast_smul_eq_nsmul E] at hd0
  have hcast : (n : E) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hy : d y = 0 := (smul_eq_zero.1 hd0).resolve_left hcast
  change a y = y
  exact sub_eq_zero.1 ((hd y).symm.trans hy)

end LinearMap
