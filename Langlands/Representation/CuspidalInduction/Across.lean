import Langlands.Representation.CuspidalInduction.DirectedPart
/-! The wall criterion with no representation-theoretic assumptions
on the two sides other than their common directed Levi type. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Langlands.Compact Langlands.Parahoric.Coefficients
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [TotallyDisconnectedSpace G]
    {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {K J U Q : Subgroup G} [CompactSpace K] [CompactSpace J]
    {smooth : IsSmooth π} {W Y : Submodule κ V}

structure Across (smooth : IsSmooth π) (K J U Q : Subgroup G)
    [CompactSpace K] [CompactSpace J]
    (hK : InvertibleProOrder κ K) (hJ : InvertibleProOrder κ J) (W Y : Submodule κ V) where
  L : Subgroup G
  compL : CompactSpace L
  D : AtPoint K L U Q
  E : AtPoint J L U Q
  N : S κ L
  simple : N.IsIrreducible
  left : W = D.part hK smooth N
  right : Y = E.part hJ smooth N
  inc : U ⊓ K ≤ U ⊓ J
  dec : Q ⊓ J ≤ Q ⊓ K

namespace Across
variable {hK : InvertibleProOrder κ K} {hJ : InvertibleProOrder κ J} (B : Across smooth K J U Q hK hJ W Y)
attribute [local instance] Across.compL

def source : DirectedPart smooth K U Q hK W :=
  ⟨B.L,B.compL,B.D,B.N,B.simple,B.left⟩

def target : DirectedPart smooth J U Q hJ Y :=
  ⟨B.L,B.compL,B.E,B.N,B.simple,B.right⟩

include B in
theorem factors (k : G) (hk : k ∈ K) : ∃ t ∈ J, ∃ q ∈ Q ⊓ K, t*q = k := by
  obtain ⟨⟨u,l,q⟩,e⟩ := B.D.product.2.2.2 ⟨k,hk⟩
  have hu : u.val.val ∈ U ⊓ K := by
    rw [← B.D.pos]
    exact Subgroup.mem_map_of_mem _ u.property
  have hq : q.val.val ∈ Q ⊓ K := by
    rw [← B.D.neg]
    exact Subgroup.mem_map_of_mem _ q.property
  exact ⟨_,J.mul_mem (B.inc hu).2 (B.E.sub l.property),_,hq,congrArg Subtype.val e⟩


def reverse : Across smooth J K Q U hJ hK Y W :=
  ⟨B.L,B.compL,B.E.swap,B.D.swap,B.N,B.simple,B.target.reverse.part,
    B.source.reverse.part,B.dec,B.inc⟩

include B in
theorem into (v : V) (hv : v ∈ W ⊓ fixedVectors π (Q ⊓ K)) :
    (localMean smooth J U hJ).avg v ∈ Y ⊓ fixedVectors π (U ⊓ J) := by
  refine ⟨?_,(localMean smooth J U hJ).fixed _⟩
  rw [B.right]
  apply B.E.lift_levi smooth B.N hJ B.simple _ _ _ rfl
  · exact B.D.neg_levi smooth B.N hK B.simple (B.left ▸ hv.1) hv.2
  exact fun g => hv.2 ⟨g.val,B.dec g.property⟩

def wall {C : Module.End κ V}
    (central : Central (π.comp J.subtype) C) (range : C.range = Y) : Wall π K W C where
  U := localMean smooth J U hJ
  Q := localMean smooth K Q hK
  Q' := localMean smooth J Q hJ
  sub := B.dec
  commuteU u hu := central.equivariant ⟨u,hu.2⟩
  commuteQ q hq := central.equivariant ⟨q,hq.2⟩
  generate j hj := by
    obtain ⟨k,hk,q,hq,e⟩ := B.factors j hj
    exact ⟨k,q,hq,e,central.equivariant ⟨k,hk⟩⟩
  contained := inf_le_right
  stable := B.source.stable
  left_pure := B.source.reverse.sees
  right_pure := by rw [range]; exact B.target.injective
  into v hv := central.fixes (range.symm ▸ (B.into v hv).1)

include B in
theorem crossing_criterion {C : Module.End κ V} (central : Central (π.comp J.subtype) C)
    (range : C.range = Y) :
    FaithfulOn (localMean smooth J U hJ).avg (W ⊓ fixedVectors π (Q ⊓ K)) ↔ SeenBy π K W C :=
  (B.wall central range).criterion

end Across
end CuspidalInduction
