import Mathlib.Algebra.Group.AddChar
import Mathlib.Basic.Complex.Basic

/-! # Complex characters trivial on a subgroup -/

namespace Langlands.HarishChandraSchwartz

variable {A : Type*} [Group A]

/-- The subgroup of characters `A → ℂˣ` trivial on the subgroup `K`. -/
def characterAnnihilator (K : Subgroup A) : Subgroup (A →* ℂˣ) where
  carrier := {χ | ∀ k ∈ K, χ k = 1}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {χ η} hχ hη k hk => by
    rw [MonoidHom.mul_apply, hχ k hk, hη k hk, mul_one]
  inv_mem' := fun {χ} hχ k hk => by
    rw [MonoidHom.inv_apply, hχ k hk, inv_one]

theorem mem_characterAnnihilator {K : Subgroup A} {χ : A →* ℂˣ} :
    χ ∈ characterAnnihilator K ↔ ∀ k ∈ K, χ k = 1 :=
  Iff.rfl

end Langlands.HarishChandraSchwartz
