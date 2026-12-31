import Langlands.Representation.CuspidalInduction.ProductFactors

/-! Lift the ordered product and the parahoric pair. -/
noncomputable section
namespace CuspidalInduction.Cover
open Langlands Filter Topology
open scoped NNReal
variable {G E T : Type*} [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E]
    {q : E →* G}

open Langlands.Parahoric
variable {K : T → Subgroup G} {j : SectionAt q K} {P : Prop}
    {B L U Q : Subgroup G} {H M W R : Subgroup E}

namespace Lifts
variable (b : Lifts j P B H) (l : Lifts j P L M)
    (u : Lifts j True U W) (v : Lifts j True Q R) (D : AtPoint B L U Q)

include b l u v D in
theorem triple :
    Function.Bijective (fun a : W.subgroupOf H × M × R.subgroupOf H =>
      a.1.val * Subgroup.inclusion (l.mono b D.sub) a.2.1 * a.2.2.val) := by
  constructor
  · rintro ⟨a,m,c⟩ ⟨a',m',c'⟩ eq
    have e : a.val.val * m.val * c.val.val = a'.val.val * m'.val * c'.val.val :=
      congrArg Subtype.val eq
    have p := congrArg q e
    simp only [map_mul] at p
    have i := D.product.2.2.1 (a₁ := (radicalProj b u D.pos a,l.project m,radicalProj b v D.neg c))
      (a₂ := (radicalProj b u D.pos a',l.project m',radicalProj b v D.neg c')) (Subtype.ext p)
    have ea : a = a' := Subtype.ext (Subtype.ext (u.inj a.property a'.property
      (congrArg (fun x => x.1.val.val) i)))
    have ec : c = c' := Subtype.ext (Subtype.ext (v.inj c.property c'.property
      (congrArg (fun x => x.2.2.val.val) i)))
    subst a' c'
    have em : m = m' := Subtype.ext (mul_left_cancel (mul_right_cancel e))
    rw [em]
  intro e
  obtain ⟨⟨a,m,c⟩,eq⟩ := D.product.2.2.2 (b.project e)
  obtain ⟨α,hα⟩ := radical_surjective b u D.pos a
  obtain ⟨γ,hγ⟩ := radical_surjective b v D.neg c
  have eq' : a.val.val * m.val * c.val.val = q e.val := congrArg Subtype.val eq
  let d := α.val⁻¹ * e * γ.val⁻¹
  have hd : q d.val = m.val := by
    change q (α.val.val⁻¹ * e.val * γ.val.val⁻¹) = _
    rw [map_mul,map_mul,map_inv,map_inv,hα,hγ,← eq']
    group
  have hm : d.val ∈ M := (l.mem _).mpr
    ⟨hd.symm ▸ m.property,((b.mem _).mp d.property).2⟩
  refine ⟨(α,⟨_,hm⟩,γ),?_⟩
  change α.val * d * γ.val = e
  simp [d,mul_assoc]

variable [IsTopologicalGroup G] [IsTopologicalGroup E] [T2Space E] [CompactSpace B]

def atPoint (op : ∀ x, IsOpen (K x : Set G))
    (stable : ∀ g : G, ∀ x, ∃ y, MovesGroup g (K x) (K y))
    (p : SectionAt.Paired K U) (n : SectionAt.Paired K Q) : AtPoint H M W R where
  sub := l.mono b D.sub
  D := ⟨W.subgroupOf H,R.subgroupOf H,continuous_subtype_val.subtype_mk _,
    radical_norm b l u D.pos D.D.normU stable,radical_norm b l v D.neg D.D.normV stable⟩
  product := ⟨radical_closed b u op p D.pos D.product.1,
    radical_closed b v op n D.neg D.product.2.1,triple b l u v D⟩
  pos := W.subgroupOf_map_subtype H
  neg := R.subgroupOf_map_subtype H

end Lifts
end CuspidalInduction.Cover
