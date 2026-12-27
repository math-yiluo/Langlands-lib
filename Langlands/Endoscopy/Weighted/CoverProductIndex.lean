import Langlands.Endoscopy.Weighted.CoverProjectedStabilizer
import Langlands.Endoscopy.Weighted.CentralProjection.CongruenceProductProof

/-! # The image index of an étale product on integral points -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.CentralProjection

section Groups

variable {P G Z H : Type*} [Group P] [Group G] [Group Z] [Group H]

/-- The part of the product kernel in the specified subgroups of the two factors. -/
def integralKernel (f : Z × H →* G) (W : Subgroup Z) (J : Subgroup H) :
    Subgroup (Z × H) :=
  f.ker ⊓ W.prod J

theorem product_relIndex (W₁ W : Subgroup Z) (J₁ J : Subgroup H) :
    (W₁.prod J₁).relIndex (W.prod J) = W₁.relIndex W * J₁.relIndex J := by
  let e := Subgroup.prodEquiv W J
  change (((W₁.subgroupOf W).prod (J₁.subgroupOf J)).comap e.toMonoidHom).index = _
  exact (Subgroup.index_comap_of_surjective ((W₁.subgroupOf W).prod (J₁.subgroupOf J))
    (f := e.toMonoidHom) e.surjective).trans (Subgroup.index_prod _ _)

/-- If the same finite index is seen on both sides of a subgroup on which the map
is injective, the cokernel index on the larger groups counts the kernel there. -/
theorem image_index_of_equal_indices (f : P →* G) {L U : Subgroup P} {K : Subgroup G}
    (hl : L ≤ U) (hk : U.map f ≤ K) (hi : Set.InjOn f (L : Set P))
    (he : L.relIndex U = (L.map f).relIndex K) (hn : L.relIndex U ≠ 0) :
    (U.map f).relIndex K = Nat.card ↥(f.ker ⊓ U) ∧ (U.map f).relIndex K ≠ 0 := by
  have hbot : L ⊓ (f.ker ⊓ U) = ⊥ := by
    refine eq_bot_iff.mpr ?_
    intro x hx
    exact hi hx.1 L.one_mem ((MonoidHom.mem_ker.mp hx.2.1).trans (map_one f).symm)
  have hm := Subgroup.relIndex_mul_relIndex _ _ _ (Subgroup.map_mono hl) hk
  rw [← he] at hm
  have hne := mul_ne_zero_iff.mp (hm.symm ▸ hn : (L.map f).relIndex (U.map f) *
    (U.map f).relIndex K ≠ 0)
  refine ⟨mul_left_cancel₀ hne.1 ?_, hne.2⟩
  have hfac := projected_index_factor f hl
  rw [← Subgroup.inf_relIndex_right L (f.ker ⊓ U), hbot, Subgroup.relIndex_bot_left] at hfac
  exact hm.trans (hfac.trans (mul_comm _ _))

end Groups

universe u v w x
variable {R : Type u} [CommRing R] {I : Ideal R} [IsAdicComplete I R]
  {G : Type v} [Group G] [TopologicalSpace G]
  {Z : Type w} [Group Z] [TopologicalSpace Z]
  {H : Type x} [Group H] [TopologicalSpace H]
  {D E F : Type u} [Group D] [Group E] [Group F]

theorem SmoothReduction.first_relIndex (g : SmoothReduction I G D) :
    g.first.toSubgroup.relIndex g.integral.toSubgroup = Nat.card D := by
  have hk : g.first.toSubgroup.subgroupOf g.integral.toSubgroup = g.red.ker := by
    ext x
    change x.val ∈ g.first ↔ g.red x = 1
    rw [g.mem_first]
    exact ⟨fun ⟨_, he⟩ => he, fun he => ⟨x.property, he⟩⟩
  rw [Subgroup.relIndex, hk, Subgroup.index_ker, MonoidHom.range_eq_top.mpr g.red_surjective,
    Subgroup.card_top]

/-- Equality of residue counts and the bijection on first congruence groups give
an integral index, without assuming surjectivity of the product on integral points. -/
theorem EtaleProductFibers.integral_index {g : SmoothReduction I G D}
    {z : SmoothReduction I Z E} {h : SmoothReduction I H F} {f : Z × H →* G}
    (hf : EtaleProductFibers I g z h f) [Finite D]
    (hk : (z.integral.toSubgroup.prod h.integral.toSubgroup).map f ≤ g.integral.toSubgroup)
    (hc : Nat.card D = Nat.card E * Nat.card F) :
    ((z.integral.toSubgroup.prod h.integral.toSubgroup).map f).relIndex g.integral.toSubgroup =
      Nat.card (integralKernel f z.integral.toSubgroup h.integral.toSubgroup) ∧
    ((z.integral.toSubgroup.prod h.integral.toSubgroup).map f).relIndex g.integral.toSubgroup ≠ 0 := by
  have hmap : (z.first.toSubgroup.prod h.first.toSubgroup).map f = g.first.toSubgroup :=
    SetLike.coe_injective hf.bijOn.image_eq
  refine image_index_of_equal_indices f (L := z.first.toSubgroup.prod h.first.toSubgroup)
    (fun _ h' => ⟨z.first_le h'.1, h.first_le h'.2⟩) hk hf.bijOn.injOn ?_ ?_
  · rw [product_relIndex, hmap, g.first_relIndex, z.first_relIndex, h.first_relIndex, hc]
  · rw [product_relIndex, z.first_relIndex, h.first_relIndex, ← hc]
    exact Nat.card_pos.ne'

end Langlands.Endoscopy.Weighted.CentralProjection
