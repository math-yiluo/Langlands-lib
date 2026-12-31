import Langlands.Representation.CuspidalInduction.Normal
/-! The direction criterion and the finite-span argument for a reverse
crossing. All isotypic subspaces are submodules of the same ambient V. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Langlands.Compact.CharZero
universe u v
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [Module κ V]
    {π : Representation κ G V}

def SeenBy (π : Representation κ G V) (J : Subgroup G) (W : Submodule κ V)
    (T : Module.End κ V) : Prop := ∀ a ∈ W, (∀ j ∈ J, T (π j a) = 0) → a = 0

/-- The source group J, left-hand space W and right-hand isotypic projector
C stay unchanged when the travel direction is replaced by the normal. -/
structure Wall (π : Representation κ G V) (J : Subgroup G) (W : Submodule κ V)
    (C : Module.End κ V) where
  U : OrbitGroup π
  Q : OrbitGroup π
  Q' : OrbitGroup π
  sub : Q'.H ≤ Q.H
  commuteU : ∀ u ∈ U.H, ∀ v, C (π u v) = π u (C v)
  commuteQ : ∀ q ∈ Q'.H, ∀ v, C (π q v) = π q (C v)
  generate : ∀ j ∈ J, ∃ k, ∃ q ∈ Q.H, k*q = j ∧ ∀ v, C (π k v) = π k (C v)
  contained : Q.H ≤ J
  stable : Stable π J W
  left_pure : SeenBy π J W Q.avg
  right_pure : FaithfulOn U.avg (LinearMap.range C ⊓ fixedVectors π Q'.H)
  into : ∀ v ∈ W ⊓ fixedVectors π Q.H, C (U.avg v) = U.avg v

namespace Wall
variable {J : Subgroup G} {W : Submodule κ V} {C : Module.End κ V}
    (d : Wall π J W C)

theorem compare {a : V} (ha : a ∈ W ⊓ fixedVectors π d.Q.H) :
    d.U.avg a = 0 ↔ C a = 0 := by
  have eq := (d.U.commutes C d.commuteU a).symm.trans (d.into a ha)
  constructor
  · intro h
    refine d.right_pure (C a) ⟨⟨a,rfl⟩,?_⟩ (eq.trans h)
    intro q
    change π q.val (C a) = C a
    rw [← d.commuteQ _ q.property]
    exact congrArg C (ha.2 ⟨q.val,d.sub q.property⟩)
  intro h
  rw [← eq,h,map_zero]

theorem criterion :
    FaithfulOn d.U.avg (W ⊓ fixedVectors π d.Q.H) ↔ SeenBy π J W C := by
  constructor
  · intro inj a ha gone
    apply d.left_pure a ha
    intro j hj
    have hh : d.Q.avg (π j a) ∈ W ⊓ fixedVectors π d.Q.H :=
      ⟨d.stable.mean d.Q d.contained (d.stable _ hj _ ha), d.Q.fixed _⟩
    apply inj _ hh
    apply (d.compare hh).mpr
    apply d.Q.test C
    intro q hq
    have h := gone _ (J.mul_mem (d.contained hq) hj)
    rw [map_mul,Module.End.mul_apply] at h
    exact h
  intro seen a ha kill
  have hz := (d.compare ha).mp kill
  apply seen a ha.1
  intro j hj
  obtain ⟨k,q,hq,rfl,hk⟩ := d.generate _ hj
  rw [map_mul,Module.End.mul_apply,show π q a = a from ha.2 ⟨q,hq⟩,hk,hz,map_zero]

theorem travel (normal : Wall π J W C)
    (hn : FaithfulOn normal.U.avg (W ⊓ fixedVectors π normal.Q.H)) :
    FaithfulOn d.U.avg (W ⊓ fixedVectors π d.Q.H) :=
  d.criterion.mpr (normal.criterion.mp hn)

end Wall

/-- The compact subgroup need not have a finite-dimensional module.
Restrict to the orbit span of the target vector before counting dimensions. -/
theorem onto_by_reverse (K U Q : OrbitGroup π) (u : U.H ≤ K.H) (q : Q.H ≤ K.H)
    {A B : Submodule κ V}
    (fwd : ∀ v ∈ A, U.avg v ∈ B) (bwd : ∀ v ∈ B, Q.avg v ∈ A)
    (inj : FaithfulOn U.avg A) (rev : FaithfulOn Q.avg B)
    (x : V) (hx : x ∈ B) : ∃ y ∈ A, U.avg y = x := by
  let D := Submodule.span κ (orbit (π.comp K.H.subtype) x)
  have hf : FiniteDimensional κ D := FiniteDimensional.span_of_finite κ
    (Set.finite_coe_iff.mp (K.finite x))
  have dx : x ∈ D := Submodule.subset_span ⟨1,by simp⟩
  have ds : Stable π K.H D := by
    intro g hg v hv
    change v ∈ Submodule.span κ (orbit _ _) at hv
    induction hv using Submodule.span_induction with
    | mem v h =>
      obtain ⟨h,rfl⟩ := h
      apply Submodule.subset_span
      refine ⟨⟨g*h.val,K.H.mul_mem hg h.property⟩,?_⟩
      change π (g*h.val) x = π g (π h.val x)
      rw [map_mul,Module.End.mul_apply]
    | zero => rw [map_zero]; exact D.zero_mem
    | add v w _ _ hv hw => rw [map_add]; exact D.add_mem hv hw
    | smul c v _ hv => rw [map_smul]; exact D.smul_mem _ hv
  let I := D ⊓ A
  let J := D ⊓ B
  have fi : FiniteDimensional κ I := FiniteDimensional.of_injective
    (Submodule.inclusion (show I ≤ D from inf_le_left)) (Submodule.inclusion_injective _)
  have fj : FiniteDimensional κ J := FiniteDimensional.of_injective
    (Submodule.inclusion (show J ≤ D from inf_le_left)) (Submodule.inclusion_injective _)
  let f : I →ₗ[κ] J := (U.avg.comp I.subtype).codRestrict J fun v =>
    ⟨ds.mean U u v.property.1,fwd _ v.property.2⟩
  let g : J →ₗ[κ] I := (Q.avg.comp J.subtype).codRestrict I fun v =>
    ⟨ds.mean Q q v.property.1,bwd _ v.property.2⟩
  have hi : Function.Injective f := fun a b h =>
    Subtype.ext (inj.inj a.property.2 b.property.2 (congrArg Subtype.val h))
  have hj : Function.Injective g := fun a b h =>
    Subtype.ext (rev.inj a.property.2 b.property.2 (congrArg Subtype.val h))
  have eq := le_antisymm (LinearMap.finrank_le_finrank_of_injective hi)
    (LinearMap.finrank_le_finrank_of_injective hj)
  obtain ⟨y,hy⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp hi
    ⟨x,dx,hx⟩
  exact ⟨y.val,y.property.2,congrArg Subtype.val hy⟩

end CuspidalInduction
