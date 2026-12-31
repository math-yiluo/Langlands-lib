import Langlands.Representation.CuspidalInduction.CoverIntersection

/-! Genuine fixed vectors for a full preimage force a trivial kernel.
This includes the case of a trivial cover, where all levels split.
For a least occurring section, the auxiliary filtration realizes
the same depth and the same starting spaces. -/
noncomputable section
namespace CuspidalInduction.Cover
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Filter Topology
open scoped NNReal
variable {G E T : Type*} [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E]
    {q : E →* G}

variable {V W : Type*} [AddCommGroup V] [Module κ V] [AddCommGroup W] [Module κ W]
    {π : Representation κ E V} {σ : Representation κ E W}
    {χ : q.ker →* κˣ} {K : T → Subgroup G} {j : SectionAt q K}

theorem Appears.equiv (a : Appears j π) (e : π.Equiv σ) : Appears j σ := by
  obtain ⟨x,v,n,fix⟩ := a
  refine ⟨x,e v,e.toLinearEquiv.map_ne_zero_iff.mpr n,fun t => ?_⟩
  exact (e.toIntertwiningMap.isIntertwining _ _ (j.lift x t) v).symm.trans (congrArg e (fix t))

theorem Appears.occurs : Appears j π ↔ ∃ x, Occurs π (j.lift x).range := by
  constructor
  · rintro ⟨x,v,n,fix⟩
    refine ⟨x,v,n,?_⟩
    rintro ⟨_,b,rfl⟩
    exact fix b
  rintro ⟨x,v,n,fix⟩
  exact ⟨x,v,n,fun b => fix ⟨_,b,rfl⟩⟩

omit [TopologicalSpace G] [TopologicalSpace E] in
theorem trivial_kernel (gen : Genuine χ π) {H : Subgroup G}
    (occ : Occurs π (H.comap q)) : Function.Injective q := by
  obtain ⟨v,n,fix⟩ := occ
  intro a b eq
  apply mul_inv_eq_one.mp
  refine scalar_test gen (LinearMap.id : Module.End κ V) (v := v) n (a := a*b⁻¹) (b := 1)
    (by rw [map_mul,map_inv,eq,mul_inv_cancel,map_one]) ?_ (fun _ => by rw [map_one];rfl)
  exact fix ⟨a*b⁻¹,by
    change q (a*b⁻¹) ∈ H
    rw [map_mul,map_inv,eq,mul_inv_cancel]
    exact H.one_mem⟩

end CuspidalInduction.Cover
