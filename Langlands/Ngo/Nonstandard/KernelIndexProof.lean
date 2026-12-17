import Langlands.Ngo.Nonstandard.HaarIndex

/-! # The kernel contribution to a relative index -/

set_option autoImplicit false

namespace Langlands.Ngo.Nonstandard

universe u v

/-- In the preimage of `f(L)` inside `U`, each left coset of `L` has a unique
representative in the kernel. -/
private lemma preimage_index {G : Type u} {H : Type v} [Group G] [Group H]
    (f : G →* H) {L U : Subgroup G} (hLU : L ≤ U) (hi : Set.InjOn f (L : Set G)) :
    L.relIndex ((L.map f).comap f ⊓ U) = Nat.card ↥(U ⊓ f.ker) := by
  let T := (L.map f).comap f ⊓ U
  have hKT : U ⊓ f.ker ≤ T := by
    intro x hx
    exact ⟨show f x ∈ L.map f from (show f x = 1 from hx.2).symm ▸ (L.map f).one_mem, hx.1⟩
  let j := Subgroup.inclusion hKT
  let q : ↥(U ⊓ f.ker) → (T ⧸ L.subgroupOf T) := fun x => QuotientGroup.mk (j x)
  suffices hq : Function.Bijective q from (Nat.card_congr (Equiv.ofBijective q hq)).symm
  constructor
  · intro x y hxy
    have h : (x : G)⁻¹ * y ∈ L := (QuotientGroup.eq (s := L.subgroupOf T)).mp hxy
    apply Subtype.ext
    apply inv_mul_eq_one.mp
    apply hi h L.one_mem
    rw [map_mul, map_inv, show f x = 1 from x.property.2, show f y = 1 from y.property.2,
      inv_one, one_mul, map_one]
  · intro z
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨l, hl, he⟩ : f x ∈ L.map f := x.property.1
    have hk : (x : G) * l⁻¹ ∈ U ⊓ f.ker := by
      refine ⟨U.mul_mem x.property.2 (U.inv_mem (hLU hl)), ?_⟩
      change f ((x : G) * l⁻¹) = 1
      rw [map_mul, map_inv, he, mul_inv_cancel]
    refine ⟨⟨_, hk⟩, QuotientGroup.eq.mpr ?_⟩
    change ((x : G) * l⁻¹)⁻¹ * x ∈ L
    rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
    exact hl

/-- The relative index factors as the size of the kernel in the larger subgroup
and the relative index of the images, including the infinite cases. -/
theorem kernelIndex {G : Type u} {H : Type v} [Group G] [Group H] (f : G →* H)
    (L U : Subgroup G) : KernelIndexStatement f L U := by
  intro hLU hi
  have h := Subgroup.relIndex_inf_mul_relIndex L ((L.map f).comap f) U
  rw [preimage_index f hLU hi, Subgroup.relIndex_comap, inf_of_le_left (L.le_comap_map f)] at h
  exact h.symm

end Langlands.Ngo.Nonstandard
