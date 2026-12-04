import Langlands.Shimura.PEL.RegularHodge
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! # Right multiplication and regular Hodge determinants -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.RegularHodge

variable {B : Type*} [Ring B] [Algebra ℝ B] (h k : ℂ →ₐ[ℝ] B)
  (u : Bˣ) (hu : h Complex.I * (u : B) = (u : B) * k Complex.I)

local notation "BC" => (ℂ ⊗[ℝ] B)

private def tensorUnit : BCˣ :=
  Units.map (Algebra.TensorProduct.includeRight : B →ₐ[ℝ] BC).toMonoidHom u

local notation "e" => Units.mulRightLinearEquiv ℂ (tensorUnit u)

include hu in
private theorem action_mulRight (x : BC) :
    e (action h Complex.I x) = action k Complex.I (e x) := by
  have ht := congrArg (fun y : B => (1 : ℂ) ⊗ₜ[ℝ] y) hu
  change (x * ((1 : ℂ) ⊗ₜ[ℝ] h Complex.I)) * ((1 : ℂ) ⊗ₜ[ℝ] (u : B)) =
    (x * ((1 : ℂ) ⊗ₜ[ℝ] (u : B))) * ((1 : ℂ) ⊗ₜ[ℝ] k Complex.I)
  simp only [mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ht]

include hu in
private theorem mulRight_mem_iff (x : BC) : e x ∈ submodule k ↔ x ∈ submodule h := by
  rw [mem_submodule_iff_I, mem_submodule_iff_I, ← action_mulRight h k u hu, ← (e).map_smul,
    (e).injective.eq_iff]

include hu in
/-- An intertwining right multiplication gives an isomorphism of the two
actual regular Hodge summands. -/
def rightUnitHodgeEquiv : submodule h ≃ₗ[ℂ] submodule k :=
  (e).ofSubmodules (submodule h) (submodule k) (by
    ext x
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (mulRight_mem_iff h k u hu y).mpr hy
    · intro hx
      obtain ⟨y, rfl⟩ := (e).surjective x
      exact ⟨y, (mulRight_mem_iff h k u hu y).mp hx, rfl⟩)

theorem rightUnitHodgeEquiv_left (a : BC) (x : submodule h) :
    rightUnitHodgeEquiv h k u hu (leftAction h a x) =
      leftAction k a (rightUnitHodgeEquiv h k u hu x) := by
  apply Subtype.ext
  change (a * x.val) * (tensorUnit u : BC) = a * (x.val * (tensorUnit u : BC))
  exact mul_assoc _ _ _

include hu in
/-- An intertwining unit preserves the characteristic polynomials of the
original left algebra action on the actual Hodge summands. -/
theorem charpoly_eq_of_rightUnit [Module.Finite ℝ B] (a : BC) :
    charpoly h a = charpoly k a := by
  let f := rightUnitHodgeEquiv h k u hu
  have hf : f.conj (leftAction h a) = leftAction k a := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := f.surjective x
    change f (leftAction h a (f.symm (f y))) = leftAction k a (f y)
    rw [f.symm_apply_apply]
    exact rightUnitHodgeEquiv_left h k u hu a y
  exact ((LinearEquiv.charpoly_conj f (leftAction h a)).symm.trans
    (congrArg LinearMap.charpoly hf))

end Langlands.Shimura.RegularHodge
