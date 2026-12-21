import Langlands.Endoscopy.Classification.SwapDerivative
import Langlands.Endoscopy.Packet.ComponentInclusion

/-! # The full component isomorphism for the swap of the two special linear factors -/

noncomputable section
namespace Langlands.Endoscopy
open Packet Packet.BlockProjection
open scoped Classical
universe u v w i g r o

namespace Packet.GoodFamily
variable {ι κ : Type*} [Fintype ι] [Fintype κ] (F : GoodFamily ι) (H : GoodFamily κ)
    (a : ι ≃ κ) (h : ∀ i j, F.iso.r i j ↔ H.iso.r (a i) (a j))

private theorem reindexInclusion (h : ∀ i j, F.iso.r i j ↔ H.iso.r (a i) (a j)) :
    BlockInclusion a.toEmbedding H F := by
  apply BlockInclusion.of_full (fun i j => (h i j).symm)
  ext j
  exact iff_of_true (Finset.mem_map.mpr ⟨a.symm j,Finset.mem_univ _,a.apply_symm_apply j⟩)
    (Finset.mem_univ _)

/-- The linear equivalence induced by relabeling all occurrences, including
repeated ones. The central relation is preserved since the index map is onto. -/
def reindexFull (h : ∀ i j, F.iso.r i j ↔ H.iso.r (a i) (a j)) : F.Full ≃ₗ[ZMod 2] H.Full := by
  let inc := F.reindexInclusion H a h
  refine LinearEquiv.ofBijective inc.inclusion ⟨inc.injective,?_⟩
  intro z
  obtain ⟨x,rfl⟩ := H.centralRelations.mkQ_surjective z
  refine ⟨F.centralRelations.mkQ (project a.toEmbedding x),?_⟩
  rw [inc.inclusion_mkQ]
  apply congrArg H.centralRelations.mkQ
  funext j
  obtain ⟨k,rfl⟩ := a.surjective j
  exact congrFun (project_pad a.toEmbedding (project a.toEmbedding x)) k

theorem reindexFull_gen (j : ι) : F.reindexFull H a h (F.gen j) = H.gen (a j) :=
  (F.reindexInclusion H a h).inclusion_gen j

end Packet.GoodFamily

namespace Classification.PacketTable.Swap
open Parameter
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    (φ : x.G.Param) (ht : x.G.Tempered φ) (hs : swapClass φ.val = x.ψ.val)
    (a : (B.P x).I ≃ (B.P ⟨x.G,x.field_eq,φ⟩).I)
    (hi : ∀ j k, (B.P x).family.iso.r j k ↔ (B.P ⟨x.G,x.field_eq,φ⟩).family.iso.r (a j) (a k))

/-- Use the quotient map prescribed by the matching of good blocks. -/
def ofReindex (φ : x.G.Param) (ht : x.G.Tempered φ) (hs : swapClass φ.val = x.ψ.val)
    (a : (B.P x).I ≃ (B.P ⟨x.G,x.field_eq,φ⟩).I)
    (hi : ∀ j k, (B.P x).family.iso.r j k ↔ (B.P ⟨x.G,x.field_eq,φ⟩).family.iso.r (a j) (a k)) :
    B.Swap x where
  φ := φ
  tempered := ht
  swapped := hs
  quotient := ((B.P x).family.reindexFull (B.P ⟨x.G,x.field_eq,φ⟩).family a hi).toAddEquiv

/-- The occurrence equivalence is the supplied one, with no further choice. -/
def blocksOfReindex
    (hd : ∀ j, (B.P x).family.dim j = (B.P ⟨x.G,x.field_eq,φ⟩).family.dim (a j)) :
    (ofReindex φ ht hs a hi).Blocks where
  index := a
  iso := hi
  dim := hd
  gen := (B.P x).family.reindexFull_gen _ a hi

namespace Blocks
variable {d : B.Swap x} (D : d.Blocks)

theorem det (s : A (B.P x).I) :
    (B.P d.original).family.det (pad D.index.toEmbedding s) = (B.P x).family.det s :=
  BlockInclusion.det_pad (fun j => (D.dim j).symm) s

/-- The generator condition determines the action on every occurrence vector. -/
theorem quotient_mkQ (s : A (B.P x).I) :
    d.quotient ((B.P x).family.centralRelations.mkQ s) =
      (B.P d.original).family.centralRelations.mkQ (pad D.index.toEmbedding s) := by
  have he : (∑ j, s j • e j) = s := by
    funext k
    simp [Finset.sum_apply,e]
  conv_lhs => rw [← he]
  change _ = (B.P d.original).family.centralRelations.mkQ (∑ j, s j • e (D.index j))
  rw [map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul (B.P x).family.centralRelations.mkQ,
    map_smul (B.P d.original).family.centralRelations.mkQ]
  have h : s j = 0 ∨ s j = 1 := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (s j)
  rcases h with hj|hj
  · rw [hj,zero_smul,zero_smul,map_zero]
  · rw [hj,one_smul,one_smul]
    exact D.gen j

theorem pairing_mkQ (j : d.old.Occ) (s : A (B.P x).I) :
    d.old.pairing j ((B.P x).family.centralRelations.mkQ s) =
      (B.packet d.original).pairing j ((B.P d.original).family.centralRelations.mkQ
        (pad D.index.toEmbedding s)) :=
  congrArg ((B.packet d.original).pairing j) (D.quotient_mkQ s)

end Blocks
end Classification.PacketTable.Swap
end Langlands.Endoscopy
