import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Units.Equiv

/-! # Infinitesimal corrections by weighted averaging -/

namespace Langlands.Ngo.Hitchin.TameInertia

open Finset

variable {G M N : Type*} [Group G] [Fintype G] [CommGroup M] [CommGroup N]

/-- For reduction `q`, an action `r` has a family of weights on its kernel
permuted by left translation and summing to the identity in additive notation. -/
structure Averaging (q : M →* N) (r : G → M →* M) where
  one : ∀ x, r 1 x = x
  mul : ∀ g h x, r (g * h) x = r g (r h x)
  stable : ∀ g x, q x = 1 → q (r g x) = 1
  weight : G → q.ker →* q.ker
  total : ∀ x : q.ker, ∏ g : G, weight g x = x
  translate : ∀ i g (x y : q.ker), r i x = (y : M) →
    r i (weight g x) = (weight (i * g) y : M)

namespace Averaging
variable {q : M →* N} {r : G → M →* M} (A : Averaging q r)
include A

/-- Correct a lift that is fixed modulo the kernel. -/
theorem fixed (z : M) (hz : ∀ g, q (r g z) = q z) :
    ∃ u : M, q u = q z ∧ ∀ i, r i u = u := by
  let d : G → q.ker := fun g ↦ ⟨r g z / z, by rw [MonoidHom.mem_ker, map_div, hz, div_self']⟩
  let p := ∏ g : G, A.weight g (d g)
  refine ⟨(p : M) * z, by rw [map_mul, show q p = 1 from p.property, one_mul], ?_⟩
  intro i
  have he : p / d i = ∏ g : G, A.weight (i * g) (d (i * g) / d i) := by
    simp_rw [map_div, prod_div_distrib]
    exact congrArg₂ (· / ·)
      (Equiv.prod_comp (Equiv.mulLeft i) (fun j ↦ A.weight j (d j))).symm
      ((Equiv.prod_comp (Equiv.mulLeft i) (fun j ↦ A.weight j (d i))).trans (A.total _)).symm
  have hp : r i p = (p : M) / (d i : M) := by
    change r i (q.ker.subtype p) = q.ker.subtype (p / d i)
    rw [he]
    unfold p
    rw [map_prod, map_prod, map_prod]
    apply prod_congr rfl
    intro g _
    refine A.translate _ _ _ _ ?_
    change r i (r g z / z) = (r (i * g) z / z) / (r i z / z)
    rw [map_div, A.mul, div_div_div_cancel_right]
  rw [map_mul, hp]
  change (p : M) / (r i z / z) * r i z = _
  rw [div_div_eq_mul_div, div_mul_cancel]

/-- The norm covers the fixed elements of the kernel. -/
theorem norm (x : M) (hx : q x = 1) (hf : ∀ g, r g x = x) :
    ∃ y : M, q y = 1 ∧ ∏ g : G, r g y = x := by
  let t : q.ker := ⟨x, hx⟩
  refine ⟨A.weight 1 t, (A.weight 1 t).property, ?_⟩
  calc
    _ = ∏ g : G, q.ker.subtype (A.weight g t) := by
      apply prod_congr rfl
      intro g _
      simpa only [mul_one] using! A.translate g 1 t t (hf g)
    _ = x := by rw [← map_prod, A.total]; rfl

/-- Every element of the kernel with trivial norm is a product of differences
of elements of the kernel. -/
theorem differences (x : M) (hx : q x = 1) (hn : ∏ g : G, r g x = 1) :
    ∃ y : G → M, (∀ g, q (y g) = 1) ∧ ∏ g : G, r g (y g) / y g = x := by
  let t : q.ker := ⟨x, hx⟩
  let z : G → q.ker := fun g ↦ ⟨r g⁻¹ x, A.stable _ _ hx⟩
  let y := fun g ↦ A.weight 1 (z g)
  have hz : ∏ g : G, z g = 1 := by
    apply Subtype.ext
    change q.ker.subtype (∏ g : G, z g) = 1
    rw [map_prod]
    exact (Equiv.prod_comp (Equiv.inv G) fun g ↦ r g x).trans hn
  refine ⟨fun g ↦ q.ker.subtype (y g), fun g ↦ (y g).property, ?_⟩
  rw [prod_div_distrib, ← map_prod]
  have hy : ∏ g, y g = 1 := by unfold y; rw [← map_prod, hz, map_one]
  rw [hy, map_one, div_one]
  calc
    _ = ∏ g : G, q.ker.subtype (A.weight g t) := by
      apply prod_congr rfl
      intro g _
      have he : r g (z g) = x := by
        change r g (r g⁻¹ x) = x
        rw [← A.mul, mul_inv_cancel, A.one]
      simpa only [mul_one] using! A.translate g 1 (z g) t he
    _ = x := by rw [← map_prod, A.total]; rfl

end Averaging
end Langlands.Ngo.Hitchin.TameInertia
