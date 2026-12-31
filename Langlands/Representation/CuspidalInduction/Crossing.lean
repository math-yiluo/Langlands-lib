import Langlands.Representation.CuspidalInduction.Across
/-! Transfer of injectivity from a normal to a non-normal direction.
The right projection comes from the entire isotypic space, including
the case when that space is zero. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Langlands.Compact
universe u v
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [TotallyDisconnectedSpace G]
    {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {K J U Q : Subgroup G} [CompactSpace K] [CompactSpace J]
    {smooth : IsSmooth π} {W Y : Submodule κ V}
    {T : Type v} [MulAction G T] {R : T → Module.End κ V}

/- At depth zero the compact group bounding both directions can have
noninvertible pro-order. Only the orbit span for this group is needed. -/
omit [T2Space G] [TotallyDisconnectedSpace G] in
theorem onto_by_compact (K : Subgroup G) (sm : IsSmooth π) (cp : IsCompact (K : Set G))
    (U Q : OrbitGroup π) (u : U.H ≤ K) (q : Q.H ≤ K)
    {A B : Submodule κ V}
    (fwd : ∀ v ∈ A, U.avg v ∈ B) (bwd : ∀ v ∈ B, Q.avg v ∈ A)
    (inj : FaithfulOn U.avg A) (rev : FaithfulOn Q.avg B)
    (x : V) (hx : x ∈ B) : ∃ y ∈ A, U.avg y = x := by
  let D := Submodule.span κ (Langlands.Compact.CharZero.orbit (π.comp K.subtype) x)
  have hf : FiniteDimensional κ D := FiniteDimensional.span_of_finite κ
    (Set.finite_coe_iff.mp (finite_restrictedOrbit π sm K cp x))
  have dx : x ∈ D := Submodule.subset_span ⟨1,by simp⟩
  have ds : Stable π K D := by
    intro g hg v hv
    change v ∈ Submodule.span κ (Langlands.Compact.CharZero.orbit _ _) at hv
    induction hv using Submodule.span_induction with
    | mem v h =>
      obtain ⟨h,rfl⟩ := h
      apply Submodule.subset_span
      refine ⟨⟨g*h.val,K.mul_mem hg h.property⟩,?_⟩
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

def OffWall (R : T → Module.End κ V) (x : T) (K J U Q : Subgroup G) : Prop :=
  ∀ m ∈ U ⊓ J, m ∉ U ⊓ K → (∃ v, R x (R (m • x) v) ≠ 0) → Switch (U ⊓ J) (Q ⊓ K) m

structure NormalData (smooth : IsSmooth π) (K J : Subgroup G)
    [CompactSpace K] [CompactSpace J]
    (hK : InvertibleProOrder κ K) (hJ : InvertibleProOrder κ J) (W Y : Submodule κ V) (R : T → Module.End κ V) (x : T) where
  U : Subgroup G
  Q : Subgroup G
  across : Across smooth K J U Q hK hJ W Y
  off : OffWall R x K J U Q

namespace Across
variable {hK : InvertibleProOrder κ K} {hJ : InvertibleProOrder κ J} (B : Across smooth K J U Q hK hJ W Y) {x : T}

include B in
theorem normal (equiv : Equivariant π R) (holds : ∀ w ∈ W, R x w = w)
    (fix : K ≤ MulAction.stabilizer G x) (off : OffWall R x K J U Q) :
    FaithfulOn (localMean smooth J U hJ).avg (W ⊓ fixedVectors π (Q ⊓ K)) := by
  refine normal_crossing (localMean smooth J U hJ) (localMean smooth K U hK) (localMean smooth K Q hK)
    B.inc (fun g h => B.source.stable g h.2) (fun g h => B.source.stable g h.2)
    B.source.injective B.source.reverse.injective R equiv x holds
    (fun g h => MulAction.mem_stabilizer_iff.mp (fix h.2)) ?_
  intro g hg small
  by_cases he : ∃ v, R x (R (g • x) v) ≠ 0
  · exact Or.inl (off g hg small he)
  exact Or.inr fun v => by_contra fun hn => he ⟨v,hn⟩

include B in
theorem travel (equiv : Equivariant π R) (holds : ∀ w ∈ W, R x w = w)
    (fix : K ≤ MulAction.stabilizer G x) (data : NormalData smooth K J hK hJ W Y R x) :
    FaithfulOn (localMean smooth J U hJ).avg (W ⊓ fixedVectors π (Q ⊓ K)) := by
  obtain ⟨C,hc,e⟩ := B.target.full.compact hJ (Factors.restricted J smooth).isSmooth
  exact (B.crossing_criterion hc e).mpr ((data.across.crossing_criterion hc e).mp
    (data.across.normal equiv holds fix data.off))

include B in
theorem bijective (equiv : Equivariant π R) {y : T}
    (hx : ∀ w ∈ W, R x w = w) (hy : ∀ w ∈ Y, R y w = w)
    (fx : K ≤ MulAction.stabilizer G x) (fy : J ≤ MulAction.stabilizer G y)
    (pos : NormalData smooth K J hK hJ W Y R x) (neg : NormalData smooth J K hJ hK Y W R y)
    (P : Subgroup G) (cp : IsCompact (P : Set G)) (left : U ⊓ J ≤ P) (right : Q ⊓ K ≤ P) :
    Set.BijOn (localMean smooth J U hJ).avg (↑(W ⊓ fixedVectors π (Q ⊓ K)) : Set V)
      (↑(Y ⊓ fixedVectors π (U ⊓ J)) : Set V) := by
  have fwd := B.travel equiv hx fx pos
  have bwd := B.reverse.travel equiv hy fy neg
  exact ⟨fun _ hv => B.into _ hv,fwd.inj,
    fun w hw => onto_by_compact P smooth cp (localMean smooth J U hJ) (localMean smooth K Q hK)
      left right B.into B.reverse.into fwd bwd w hw⟩

end Across
end CuspidalInduction
