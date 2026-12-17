import Langlands.Endoscopy.Generic.Descent
import Langlands.Endoscopy.Packet.ComponentProjection
import Mathlib.Algebra.Order.BigOperators.Group.Multiset

/-! # Strict descent for the two twisted endoscopic factors -/

namespace Langlands.Endoscopy.Generic
open ECR Packet
open scoped Classical

universe u v w i
variable {C : Catalog.{u,v,w}} {P : Parameter.{u,v,w,i} C}

/-- Partition the multiset before either twist. -/
theorem split_blocks (s : A P.I) : P.plus s + P.minus s = P.blocks := by
  unfold Parameter.plus Parameter.minus Parameter.blocks Catalog.expand
  rw [add_right_comm, add_assoc P.bad, ← Multiset.map_add]
  rw [Finset.filter_val, Finset.filter_val, Multiset.filter_add_not]

/-- Each side contains a good summand, even if some summands are repeated. -/
theorem split_good_blocks {s : A P.I} (hne : P.family.centralRelations.mkQ s ≠ 0) :
    (∃ j, P.block j ∈ P.plus s) ∧ (∃ j, P.block j ∈ P.minus s) := by
  have hp : ∃ j, s j = 0 := by
    by_contra! h
    have hbin : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    have hz : s = z P.I := funext fun j => (hbin (s j)).resolve_left (h j)
    exact hne (hz ▸ P.family.central_zero)
  have hn : ∃ j, s j ≠ 0 := by
    by_contra! h
    have hz : s = 0 := funext h
    exact hne (hz ▸ map_zero P.family.centralRelations.mkQ)
  obtain ⟨j, hj⟩ := hp
  obtain ⟨k, hk⟩ := hn
  refine ⟨⟨j, Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr ?_)))⟩, ⟨k, ?_⟩⟩
  · exact Multiset.mem_map_of_mem _ (by simp [hj])
  · exact Multiset.mem_map_of_mem _ (by simp [hk])

private theorem dimension_pos {B : Multiset C.Block} {b : C.Block} (h : b ∈ B) :
    0 < C.dimension B :=
  lt_of_lt_of_le (show 0 < C.dim b from Nat.mul_pos (C.lPos b) (C.arthurPos b))
    (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ h))

theorem factor_dimension (ht : TwistDimensions C) {B : Multiset C.Block} (F : P.Factor B) :
    C.dimension F.param.blocks = C.dimension B := by
  have h : C.dim ∘ C.twist F.eta = C.dim :=
    funext fun b => (ht F.eta F.isCharacter F.selfDual b).1
  rw [F.twisted, Catalog.dimension, Multiset.map_map, h, Catalog.dimension]

theorem factor_tempered (ht : TwistDimensions C) {B : Multiset C.Block} (F : P.Factor B)
    (hb : B ≤ P.blocks) (h : TemperedBlocks P) : TemperedBlocks F.param := by
  intro b hmem
  rw [F.twisted] at hmem
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hmem
  exact (ht F.eta F.isCharacter F.selfDual a).2.trans (h a (Multiset.mem_of_le hb ha))

theorem TemperedBlocks.sArthur_eq_zero (h : TemperedBlocks P) : P.sArthur = 0 := by
  have ha (j : P.I) : C.arthurDim (P.block j) = 1 := by
    apply h
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr
      (Multiset.mem_map_of_mem _ (by simp)))))
  simp [Parameter.sArthur, ha]

/-- The standard degree decreases separately on the two factors. -/
theorem splitDescent : SplitDescentStatement.{u,v,w,i} := by
  intro C ht P s hne D
  have he := split_blocks (P := P) s
  obtain ⟨⟨j, hj⟩, ⟨k, hk⟩⟩ := split_good_blocks (P := P) hne
  have hp := dimension_pos (C := C) hj
  have hn := dimension_pos (C := C) hk
  have hsum : C.dimension (P.plus s) + C.dimension (P.minus s) = C.dimension P.blocks := by
    rw [← he, Catalog.dimension, Catalog.dimension, Catalog.dimension, Multiset.map_add,
      Multiset.sum_add]
  rw [factor_dimension ht D.pos, factor_dimension ht D.neg]
  refine ⟨hsum, by omega, by omega, fun h => ?_⟩
  have hpos := factor_tempered ht D.pos (by rw [← he]; exact le_self_add) h
  have hneg := factor_tempered ht D.neg (by rw [← he]; exact le_add_self) h
  exact ⟨hpos, hneg, h.sArthur_eq_zero, hpos.sArthur_eq_zero, hneg.sArthur_eq_zero⟩

end Langlands.Endoscopy.Generic
