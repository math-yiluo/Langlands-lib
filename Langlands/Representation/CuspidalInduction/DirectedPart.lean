import Langlands.Representation.CuspidalInduction.BlockTests
/-! Local flat data for a directed line. The two projections are
ordinary orbit averages in the ambient space. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Langlands.Compact Langlands.Parahoric.Coefficients
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [TotallyDisconnectedSpace G]
    {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {K U Q L : Subgroup G} [CompactSpace K] (smooth : IsSmooth π)
    {W : Submodule κ V}

def localMean (smooth : IsSmooth π) (K U : Subgroup G) [CompactSpace K] (hK : InvertibleProOrder κ K) : OrbitGroup π :=
  (Factors.compact K hK smooth).part (U ⊓ K) inf_le_right

structure DirectedPart (smooth : IsSmooth π) (K U Q : Subgroup G)
    [CompactSpace K] (hK : InvertibleProOrder κ K) (W : Submodule κ V) where
  L : Subgroup G
  compL : CompactSpace L
  D : AtPoint K L U Q
  N : S κ L
  simple : N.IsIrreducible
  part : W = D.part hK smooth N

namespace DirectedPart
variable {smooth} {hK : InvertibleProOrder κ K} (F : DirectedPart smooth K U Q hK W)
attribute [local instance] DirectedPart.compL

def reverse : DirectedPart smooth K Q U hK W := by
  let _ := F.compL
  exact ⟨F.L,F.compL,F.D.swap,F.N,F.simple,F.part.trans (F.D.swap_part hK smooth F.N)⟩

include F in
theorem full : Full (π.comp K.subtype) W := by
  rw [F.part]
  exact F.D.full hK smooth F.N

include F in
theorem stable : Stable π K W := fun g hg => F.full.stable ⟨g,hg⟩

include F in
theorem hits (v : V) (hv : v ∈ W) :
    (localMean smooth K U hK).avg v ∈ W ⊓ fixedVectors π (U ⊓ K) :=
  ⟨F.stable.mean (localMean smooth K U hK) inf_le_right hv,(localMean smooth K U hK).fixed v⟩


include F in
theorem sees : SeenBy π K W (localMean smooth K U hK).avg := by
  rw [F.part]
  exact F.D.seen hK smooth F.simple _ rfl

include F in
theorem injective : FaithfulOn (localMean smooth K U hK).avg (W ⊓ fixedVectors π (Q ⊓ K)) := by
  rw [F.part]
  exact F.D.faith hK smooth F.simple _ rfl

include F in
theorem nonzero (h : W ≠ ⊥) : ∃ v ∈ W, v ∈ fixedVectors π (U ⊓ K) ∧ v ≠ 0 := by
  rw [F.part] at h ⊢
  exact F.D.fixed_exists hK smooth F.simple h

include F in
theorem onto (v : V) (hv : v ∈ W ⊓ fixedVectors π (U ⊓ K)) :
    ∃ w ∈ W ⊓ fixedVectors π (Q ⊓ K), (localMean smooth K U hK).avg w = v :=
  onto_by_reverse (A := W ⊓ fixedVectors π (Q ⊓ K)) (B := W ⊓ fixedVectors π (U ⊓ K))
    (Factors.compact K hK smooth) (localMean smooth K U hK) (localMean smooth K Q hK)
    inf_le_right inf_le_right (fun w hw => F.hits w hw.1) (fun w hw => F.reverse.hits w hw.1)
    F.injective F.reverse.injective v hv

include F in
theorem internal :
    Set.BijOn (localMean smooth K U hK).avg
      (↑(W ⊓ fixedVectors π (Q ⊓ K)) : Set V) (↑(W ⊓ fixedVectors π (U ⊓ K)) : Set V) :=
  ⟨fun _ h => F.hits _ h.1,F.injective.inj,fun w h => F.onto w h⟩

end DirectedPart
end CuspidalInduction
