import Langlands.LinearAlgebra.InvariantsBaseChange

/-! # Base change of the fixed submodule by averaging -/

set_option autoImplicit false
open scoped TensorProduct

namespace Langlands.LinearAlgebra

theorem invariantsBaseChange : InvariantsBaseChangeStatement := by
  classical
  intro R _ S _ _ G _ _ M _ _ N _ _ ρ σ e hG he
  let _ := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at hG
  have hS : IsUnit (Fintype.card G : S) := by
    simpa only [map_natCast] using hG.map (algebraMap R S)
  let u : M →ₗ[R] M := ∑ g : G, ρ g
  have hu (m : M) : u m = ∑ g : G, ρ g m := LinearMap.sum_apply _ _ _
  let p : M →ₗ[R] ρ.invariants := u.codRestrict _ fun m g => by
    rw [hu, map_sum]
    simpa only [map_mul, Module.End.mul_apply] using
      (Group.mulLeft_bijective g).sum_comp (fun h => ρ h m)
  have hp (m : ρ.invariants) : p m.val = Fintype.card G • m := by
    apply Subtype.ext
    change u m.val = Fintype.card G • m.val
    have hm : ∀ g, ρ g m.val = m.val := m.property
    simp only [hu, hm, Finset.sum_const, Finset.card_univ]
  let i := ρ.invariants.subtype.baseChange S
  have hi (x : S ⊗[R] ρ.invariants) : e (i x) ∈ σ.invariants := by
    induction x using TensorProduct.inductionOn with
    | tmul s m =>
      intro g
      change σ g (e (s ⊗ₜ[R] m.val)) = e (s ⊗ₜ[R] m.val)
      rw [he, m.property g]
    | add x y hx hy => rw [map_add, map_add]; exact σ.invariants.add_mem hx hy
  let f := (e.toLinearMap.comp i).codRestrict σ.invariants hi
  have left (x : S ⊗[R] ρ.invariants) : p.baseChange S (i x) = (Fintype.card G : S) • x := by
    rw [Nat.cast_smul_eq_nsmul]
    induction x using TensorProduct.inductionOn with
    | tmul s m =>
      change s ⊗ₜ[R] (p m.val) = _
      rw [hp, ← TensorProduct.mk_apply, map_nsmul, TensorProduct.mk_apply]
    | add x y hx hy => rw [map_add, map_add, hx, hy, smul_add]
  have right (x : S ⊗[R] M) : (f (p.baseChange S x)).val = ∑ g : G, σ g (e x) := by
    induction x using TensorProduct.inductionOn with
    | tmul s m =>
      change e (s ⊗ₜ[R] u m) = _
      simp only [hu, TensorProduct.tmul_sum, map_sum, he]
    | add x y hx hy =>
      simp only [map_add, Submodule.coe_add, hx, hy, Finset.sum_add_distrib]
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      have hxy : i x = i y := e.injective (congrArg Subtype.val h)
      exact hS.smul_left_cancel.mp ((left x).symm.trans ((congrArg _ hxy).trans (left y)))
    · intro y
      obtain ⟨z, hz⟩ := (hS.smul_bijective (β := σ.invariants)).surjective y
      refine ⟨p.baseChange S (e.symm z.val), ?_⟩
      apply Subtype.ext
      rw [right, e.apply_symm_apply]
      have hfix : ∀ g, σ g z.val = z.val := z.property
      simp only [hfix, Finset.sum_const, Finset.card_univ]
      exact (Nat.cast_smul_eq_nsmul S _ z.val).symm.trans (congrArg Subtype.val hz)
  exact ⟨LinearEquiv.ofBijective f hf, fun _ _ => rfl⟩

end Langlands.LinearAlgebra
