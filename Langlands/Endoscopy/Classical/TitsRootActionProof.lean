import Langlands.Endoscopy.Classical.TitsRootAction
import Langlands.Endoscopy.Classical.TitsCentralLatticeProof

/-! # Orthogonality of the signed action and preservation of absolute coroots -/

namespace Langlands.Endoscopy.ClassicalTits

variable {n : ℕ} {k : Kind}

namespace Signed

theorem act_identity (x : Lattice n) : (identity n).act x = x := by
  ext i
  simp [identity, act]

theorem inverse_act_act (w : Signed n) (x : Lattice n) : w.inverse.act (w.act x) = x := by
  ext i
  cases hf : w.flip i <;> simp [act, inverse, hf]

theorem act_inverse_act (w : Signed n) (x : Lattice n) : w.act (w.inverse.act x) = x := by
  apply Coroot.act_injective w.inverse
  exact w.inverse_act_act (w.inverse.act x)

/-- Reindex by the source coordinate. Both factors have the same sign. -/
theorem dotProduct_act (w : Signed n) (x y : Lattice n) :
    dotProduct (w.act x) (w.act y) = dotProduct x y := by
  unfold dotProduct
  refine Fintype.sum_equiv w.perm.symm _ _ fun i => ?_
  cases hf : w.flip (w.perm.symm i) <;> simp [act, hf]

theorem valid_inverse {w : Signed n} (hw : w.valid k) : w.inverse.valid k :=
  fun hk i => hw hk (w.perm.symm i)

end Signed

open scoped Pointwise

/-- A valid action preserves the full absolute coroot system. -/
theorem Coroot.act_mem_union {w : Signed n} (hw : w.valid k) {r : Lattice n}
    (hr : r ∈ positive k n ∪ -positive k n) : w.act r ∈ positive k n ∪ -positive k n := by
  simp only [Finset.mem_union, Finset.mem_neg'] at hr ⊢
  rcases hr with h | h
  · exact Coroot.act_sign hw h
  · simpa only [map_neg, neg_neg] using (Coroot.act_sign hw h).symm

/-- The signed action is orthogonal in every rank and preserves the absolute
coroots whenever it is valid for the given kind. -/
theorem rootAction : RootActionStatement := by
  intro n w
  refine ⟨Signed.act_identity, fun b => Coroot.act_comp b w, w.inverse_act_act,
    w.act_inverse_act, ⟨Coroot.act_injective w, fun x => ⟨w.inverse.act x, w.act_inverse_act x⟩⟩,
    w.dotProduct_act, fun k => ⟨?_, fun hw => ?_⟩⟩
  · exact Finset.disjoint_left.mpr fun _ h hn => Coroot.neg_not_pos h (Finset.mem_neg'.mp hn)
  · exact ⟨Signed.valid_inverse hw, fun _ hb => Coroot.valid_comp hw hb,
      fun _ hr => Coroot.act_mem_union hw hr⟩

end Langlands.Endoscopy.ClassicalTits
