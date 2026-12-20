import Langlands.Endoscopy.CoTempered.MixedAction

/-! # The scalar action and the dual constituent of the smaller mixed induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet PacketTable.Transfers.Operators
open scoped Classical

universe u v w i g r o a z

/-- (A-LIR) on the smaller induction yields its scalar action, and the dual of
each marked constituent from a residual head is a head at ambient rank. -/
theorem mixedAction : MixedActionStatement.{u,v,w,i,g,r,o,a,z} := by
  intro head realization aubert finite ofALIR W _ _ K B D R x y t p N q H h L Z M C
  -- the inputs on the dual side and the constituents induced from residual heads
  obtain ⟨⟨inputs⟩, heads⟩ := realization head R q H h L C.d M C.F C.T C.V C.modules
    C.tempD C.pairedD C.independent₀ C.transfer₀ C.inner C.dual C.independent
  -- the conditions of Lemma 1.10.2 through Aubert duality
  obtain ⟨-, -, free, disjoint, same⟩ := aubert p N q H M inputs C.J C.independent
  obtain ⟨Y, _, _, word, rep⟩ := C.order
  refine ⟨ofALIR R p N C.realize free disjoint C.paired C.characters C.ecr C.alir
    (finite R p word rep), free, disjoint, ?_⟩
  intro j i hj
  have mem : C.J.ambient ((B.packet x).label (N.matchOcc j)) ∈
      summands (H.label (C.J.residual ((B.packet p.residual).label j.1))) := by
    rw [N.preserves j]
    change _ ∈ summands (H.label (C.J.residual ((B.packet p.residual).toSupport j.1).val))
    rw [← same ((B.packet p.residual).toSupport j.1)]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ _)
  obtain ⟨b, -, hb⟩ := Multiset.mem_map.mp mem
  -- move the summand to the residual head `C.F.quotient i`
  revert b
  rw [hj]
  intro b hb
  obtain ⟨one, l, hl⟩ := (heads i).2.2 b
  -- the ambient head at the inner occurrence and its signs
  obtain ⟨k, hk, sign⟩ := ((head D t y C.e { M with base := M.extend M.base } C.V C.U
    C.tempE C.pairedE C.independent C.transfer).2 (L.matchOcc ⟨i, l⟩)).2
  refine ⟨k, l, ?_, ?_, hk, sign⟩
  · rw [hk, ← hl, hb]
  · rw [hk, ← hl]
    exact one

end Langlands.Endoscopy.CoTempered
