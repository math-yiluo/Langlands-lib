import Langlands.Endoscopy.CoTempered.SwapPresentation
import Langlands.Endoscopy.Classification.LocalAubertSign
import Langlands.Endoscopy.CoTempered.JacquetAmbient

/-! # Ambient rows from the exchange of block classes -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet
open scoped Classical
universe u g r i o w t v k a l h
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok}
    {T : JacquetTable B W} {D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L}

/-- The family row on the ambient key, with its Weil classes and the exchange
of the two special linear factors on block characters. -/
structure JacquetRow (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)
    (T : JacquetTable B W) (D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L) where
  row : B.AubertRow D.I c.key
  assigned : row.Assigned D.dual
  swap : Equiv.Perm B.C.Block
  exchange : ExchangesAt B c.key swap
  component : SwapComponent swap row.swap
  present : ∀ z, B.Presents z
  independent : LinearIndependent ℂ (fun b : B.C.Block => fun z =>
    Matrix.trace ((B.block c.key.G c.key.field_eq b).val z).val)
  bases : row.Bases
  names : ∀ j, bases.base j = D.basis (c.ambientName j)
  read : ∀ j k, (B.P row.swap.original).block k = swap ((B.P c.key).block j) →
    D.basis (T.L.label row.swap.original k).1 = bases.base j ∧
    (T.L.label row.swap.original k).2 = B.C.arthurDim ((B.P c.key).block j)
  distinguish : ∀ j k, bases.base j = bases.base k →
    B.C.arthurDim ((B.P c.key).block j) = B.C.arthurDim ((B.P c.key).block k) →
    (B.P c.key).block j = (B.P c.key).block k
  injective : Function.Injective (B.packet row.swap.original).pairing

namespace JacquetRow

omit [DecidableEq W] in
/-- The ambient key has only good blocks when the inserted block has good type. -/
theorem good (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)
    (same : B.C.goodType (B.P c.key).group (c.pres.gl c.T.j)) : (B.P c.key).bad = 0 := by
  apply Multiset.eq_zero_of_forall_notMem
  intro b hb
  apply ((B.P c.key).other b hb).1
  have mem : b ∈ (B.P c.key).blocks := Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl hb)))
  rw [c.pres.blocks] at mem
  have ins (j : Fin c.pres.t) : B.C.goodType (B.P c.key).group (c.pres.gl j) := by
    have he : j = c.T.j := Fin.ext (by have := c.T.one; omega)
    exact he.symm ▸ same
  rcases Multiset.mem_add.mp mem with h | h
  · rcases Multiset.mem_add.mp h with h | h
    · simp only [ECR.Parameter.blocks, ECR.Catalog.expand,c.blocks.good,Multiset.map_zero,
        zero_add,add_zero] at h
      obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp h
      rw [← c.pres.keeps]
      exact (B.P c.key).good _
    · obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp h
      exact ins j
  · obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp h
    rw [Function.comp_apply,c.pres.selfDual]
    exact ins j

variable (M : JacquetRow c T D)

/-- Construct the ambient comparison on the common packet table. In
particular repeated indices are separated only up to block equality. -/
theorem ambient (labels : SwapLabelsStatement.{t,v,k,i,g,r,o})
    (same : B.C.goodType (B.P c.key).group (c.pres.gl c.T.j)) :
    ∃ A : JacquetAmbient c T D, A.row = M.row := by
  obtain ⟨_,_,e,idx,hidx,_,_⟩ := labels c.key M.row.swap.φ M.swap M.row.swap.swapped
    (M.present _) (M.present _) M.exchange M.independent
  have clean : (B.P M.row.swap.original).bad = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro b hb
    have mem : b ∈ (B.P M.row.swap.original).blocks :=
      Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl hb)))
    rw [← e] at mem
    simp only [ECR.Parameter.blocks, ECR.Catalog.expand,good c same,Multiset.map_zero,
      zero_add,add_zero,Multiset.map_map] at mem
    obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp mem
    apply ((B.P M.row.swap.original).other _ hb).1
    rw [show (B.P M.row.swap.original).group = (B.P c.key).group from
      B.unique ((B.group_eq _).trans (B.group_eq c.key).symm)]
    exact M.exchange.good _ ((B.P c.key).good j)
  have read (j) := M.read j _ (hidx j)
  refine ⟨⟨same,M.row,M.assigned,clean,idx,?_,?_,fun j => M.component _ _ (hidx j),?_,?_,
    M.injective⟩,rfl⟩
  · intro j
    exact Prod.ext (D.basis.injective ((read j).1.trans (M.names j))) (read j).2
  · intro j k eq
    obtain ⟨x,rfl⟩ := idx.surjective j
    obtain ⟨y,rfl⟩ := idx.surjective k
    rw [hidx,hidx]
    apply congrArg M.swap
    apply M.distinguish
    · exact (read x).1.symm.trans ((congrArg (fun z => D.basis z.1) eq).trans (read y).1)
    · exact (read x).2.symm.trans ((congrArg Prod.snd eq).trans (read y).2)
  · intro j
    rw [← M.names]
    exact M.bases.fixed j
  · intro j hj
    rw [← M.names]
    exact M.bases.middle j hj

end JacquetRow
end Langlands.Endoscopy.CoTempered
