import Langlands.Endoscopy.CoTempered.ComponentOrderedFibers
import Langlands.Endoscopy.CoTempered.OrderedFibersProof

/-! # Bounded connected fibers with component-tempered input -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Tempered
open Langlands.Aubert.Twisted
open scoped Classical
universe t v k i g r o a

namespace OrderedSwap
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {x : Key K}

/-- The degree cutoff leaves the determinant permutation on occurrences
unchanged after attaching the bound to its values. -/
private theorem cut_action {N : ℕ} (ha : B.EvenAction x) :
    (StarBounded.table B N).EvenAction x := by
  intro he
  obtain ⟨χ,d,hχ,hd,⟨D⟩⟩ := ha he
  refine ⟨χ,d,hχ,hd,⟨?_⟩⟩
  exact {
    perm := {
      toFun := fun b => ⟨D.perm b.val,b.property⟩
      invFun := fun b => ⟨D.perm.symm b.val,b.property⟩
      left_inv := fun b => Subtype.ext (D.perm.symm_apply_apply b.val)
      right_inv := fun b => Subtype.ext (D.perm.apply_symm_apply b.val) }
    label := fun b => D.label b.val
    weight := fun b => D.weight b.val }

end OrderedSwap

open OrderedSwap

theorem componentOrderedFibers : ComponentOrderedFibersStatement.{t,v,k,i,g,r,o,a} := by
  refine ⟨orderedFibers.{t,v,k,i,g,r,o,a}.1, ?_⟩
  intro V _ _ L G ht hb K B x le temp ha
  have action : B.EvenAction x := cut_action ha
  refine ⟨action, fun I => orderedFibers.{t,v,k,i,g,r,o,a}.1 B I x ?_ ?_ ?_ action⟩
  · obtain ⟨H,rfl,φ⟩ := x
    have hp := (ht H le φ temp).1.1
    exact ⟨hp.1, fun j => hp.2 j.val⟩
  · obtain ⟨H,rfl,φ⟩ := x
    have hm := (ht H le φ temp).2.2.1.1
    exact fun _ _ e => Subtype.ext (hm (Subtype.ext e))
  · obtain ⟨H,rfl,φ⟩ := x
    obtain ⟨hi,hs⟩ := hb H le φ temp
    refine ⟨fun _ _ e => Subtype.ext (hi e), ?_⟩
    intro χ
    obtain ⟨j,e⟩ := hs χ
    exact ⟨⟨j,le⟩,e⟩

end Langlands.Endoscopy.CoTempered
