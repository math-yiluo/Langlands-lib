import Langlands.Representation.CuspidalInduction.Constituent
/-! The two averages at the first cell and the endpoint force a
contradiction. The inputs to this argument contain no endpoint maps. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Langlands.Compact
universe u v w z
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [Module κ V]
    {π : Representation κ G V} {K J : Subgroup G}
    {I : Type w} {L : Type z} {F : Layer π K I} {B : Layer π J L} {Y : Module.End κ V}

/-- The group input in the apartment of the extended segment. X and
Z are the two endpoint groups. The first forward average is taken in U. -/
structure LineGroups (π : Representation κ G V) (X Z : Subgroup G) where
  Qx : OrbitGroup π
  Qz : Subgroup G
  U : OrbitGroup π
  Uz : OrbitGroup π
  grow : U.H ≤ Uz.H
  shrink : Qz ≤ Qx.H
  fwd : Uz.H ≤ Z
  back : Qz ≤ Z
  atX : ∀ k ∈ X, ∃ u ∈ Z, ∃ m ∈ X, (∀ a, a ∈ Qx.H ↔ m*a*m⁻¹ ∈ Qx.H) ∧
    ∃ q ∈ Qx.H, u*m*q = k
  atZ : ∀ k ∈ Z, ∃ u ∈ Uz.H, ∃ m, (∀ a, a ∈ Uz.H ↔ m*a*m⁻¹ ∈ Uz.H) ∧
    ∃ q ∈ Qz, u*m*q = k

namespace LineGroups
variable (D : LineGroups π K J)

/-- The two pure constituents and the first average are the remaining
representation-theoretic input. The inclusion concerns the first stalk,
not an identification of the entire left isotypic component. -/
structure Connects (M : Subrepresentation (π.comp K.subtype))
    (N : Subrepresentation (π.comp J.subtype)) (Y : Module.End κ V) : Prop where
  left : ∃ w ∈ M, w ∈ fixedVectors π D.Qx.H ∧ w ≠ 0
  right : ∃ w ∈ N, w ∈ fixedVectors π D.Uz.H ∧ w ≠ 0
  into : ∀ v ∈ M, v ∈ fixedVectors π D.Qx.H → D.U.avg v ∈ Y.range
  comm : ∀ u ∈ D.U.H, ∀ v, Y (π u v) = π u (Y v)

theorem incompatible (e : Endpoints F B Y) (mid : ∀ v, Y (Y v) = Y v)
    (d : D.Connects e.M e.N Y) : False := by
  obtain ⟨a,ha,fixed,ne⟩ := atom_fixed_image e.left e.visible e.equiv D.Qx d.left D.atX
  have kill : D.U.avg a = 0 := by
    have eq : Y (D.U.avg a) = D.U.avg a := by
      obtain ⟨v,h⟩ := d.into a ha fixed
      rw [← h,mid]
    rw [← eq,D.U.commutes Y d.comm,show Y a = 0 from e.killed ha,map_zero]
  have fq : e.c a ∈ fixedVectors π D.Qz := by
    intro q
    have eq : e.c (π q.val a) = π q.val (e.c a) := e.equiv ⟨q.val,D.back q.property⟩ a
    exact eq.symm.trans (congrArg e.c (fixed ⟨q.val,D.shrink q.property⟩))
  apply ne
  refine atom_inject e.right D.Uz D.Qz d.right D.atZ _ ⟨e.into _,fq⟩ ?_
  rw [← D.Uz.commutes e.c (fun g hg => e.equiv ⟨g,D.fwd hg⟩),
    ← (D.U.nested D.Uz D.grow a).2,kill,map_zero,map_zero]

end LineGroups

theorem Layer.first_at [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace K] [T2Space K] [TotallyDisconnectedSpace K]
    [CompactSpace J] [T2Space J] [TotallyDisconnectedSpace J]
    (F : Layer π K I) (B : Layer π J L) (hK : InvertibleProOrder κ K) (hJ : InvertibleProOrder κ J) (smooth : IsSmooth π)
    (equiv : CommutesWith (π.comp K.subtype) Y)
    (nest : ∀ v, F.proj hK smooth (Y v) = Y v ∧ Y (F.proj hK smooth v) = Y v)
    (idem : ∀ v, Y (Y v) = Y v)
    (line : ∀ e : Endpoints F B Y, ∃ D : LineGroups π K J, D.Connects e.M e.N Y)
    (v : V) :
    B.proj hJ smooth (F.proj hK smooth v) = B.proj hJ smooth (Y v) := by
  by_contra ne
  obtain ⟨e⟩ := F.failure B hK hJ smooth equiv nest idem ne
  obtain ⟨D,h⟩ := line e
  exact D.incompatible e idem h

end CuspidalInduction
