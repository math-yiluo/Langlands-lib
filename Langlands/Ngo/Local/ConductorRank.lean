import Langlands.Ngo.Local.CameralArc
import Langlands.Representation.NormLattice

/-! # The fixed toral Lie algebra and the norm lattice -/

set_option autoImplicit false
noncomputable section

universe u v w z t

open scoped TensorProduct
open Langlands.Representation

namespace Langlands.Ngo.Local

variable (K : Type u) [Field K] {ι : Type v} {X : Type w} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] (P : RootDatum ι X Y)

/-- Extension of additive forms identifies lattice invariants with Lie invariants. -/
def invariantFormsLieEquiv (H : Subgroup P.weylGroup) :
    invariantForms (characterAction P) H K ≃ₗ[K] fixedSpace (lieAction K P) H := by
  let e : (X →ₗ[ℤ] K) ≃ₗ[K] toralLie K X := LinearMap.liftBaseChangeEquiv K
  refine e.ofSubmodules _ _ ?_
  ext f
  rw [Submodule.mem_map_equiv]
  constructor
  · intro h g hg
    apply e.symm.injective
    ext x
    change lieAction K P g f (1 ⊗ₜ[ℤ] x) = f (1 ⊗ₜ[ℤ] x)
    rw [lieAction_apply]
    exact h g⁻¹ (H.inv_mem hg) x
  · intro h g hg x
    have he := congrArg (fun l : toralLie K X => l (1 ⊗ₜ[ℤ] x)) (h g⁻¹ (H.inv_mem hg))
    rw [lieAction_apply, inv_inv] at he
    exact he

variable [Module.Free ℤ X] [Module.Finite ℤ X]

theorem finrank_fixedSpace_lieAction (H : Subgroup P.weylGroup) [Finite H]
    (hH : (Nat.card H : K) ≠ 0) :
    Module.finrank K (fixedSpace (lieAction K P) H) =
      Module.finrank ℤ (normLattice (characterAction P) H) := by
  rw [← (invariantFormsLieEquiv K P H).finrank_eq, finrank_invariantForms _ _ K hH]

/-- The conductor is precisely the loss of rank under the norm. -/
theorem conductor_add_normRank {Γ : Type t} [Group Γ] (π : Γ →* P.weylGroup)
    [Finite π.range] (hπ : (Nat.card π.range : K) ≠ 0) :
    conductor (lieAction K P) π + Module.finrank ℤ (normLattice (characterAction P) π.range) =
      Module.finrank ℤ X := by
  rw [← finrank_fixedSpace_lieAction K P π.range hπ, conductor,
    Nat.sub_add_cancel (Submodule.finrank_le _)]
  unfold toralLie
  rw [Subspace.dual_finrank_eq, Module.finrank_baseChange]

end Langlands.Ngo.Local
