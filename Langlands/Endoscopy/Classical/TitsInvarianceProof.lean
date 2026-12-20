import Langlands.Endoscopy.Classical.TitsInvariance
import Langlands.Endoscopy.Classical.TitsCentralLatticeProof
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! # Symmetries of the returning set and the split center -/

namespace Langlands.Endoscopy.ClassicalTits

open scoped Pointwise

variable {n : ℕ} {k : Kind} {r : Lattice n} {s : Signed n}

/-- The integral fixed lattice of a reflection is the orthogonal complement of its normal. -/
theorem Reflects.act_eq_self_iff (hs : Reflects r s) (x : Lattice n) :
    s.act x = x ↔ dotProduct r x = 0 := by
  calc
    s.act x = x ↔ dotProduct r r • (x - s.act x) = 0 := by
      rw [smul_eq_zero, dotProduct_self_eq_zero, or_iff_right hs.1, sub_eq_zero, eq_comm]
    _ ↔ (2 * dotProduct r x) • r = 0 := by rw [hs.2 x]
    _ ↔ dotProduct r x = 0 := by
      rw [smul_eq_zero, or_iff_left hs.1, mul_eq_zero, or_iff_right two_ne_zero]

private theorem preserves_coroots
    (h : ∀ x ∈ positive k n, s.act x ∈ positive k n ∨ -s.act x ∈ positive k n) :
    ∀ x ∈ positive k n ∪ -positive k n, s.act x ∈ positive k n ∪ -positive k n := by
  simp only [Finset.mem_union, Finset.mem_neg']
  rintro x (hx | hx)
  · exact h x hx
  · simpa only [map_neg, neg_neg] using (h (-x) hx).symm

variable {L M N : Levi k n} {a b : Signed n}

theorem Levi.Relative.galois_symmetry (ha : L.Relative M a) (hb : M.Relative N b)
    (hL : L.Standard) (hM : M.Standard) (hN : N.Standard) : L.Symmetry a b L.galois := by
  refine ⟨fun _ hx => hx.1, preserves_coroots ?_, ha.image_returning_galois hb hL hM hN⟩
  intro x hx
  exact .inl (hL.2.1 ▸ Finset.mem_image_of_mem L.galois.act hx)

theorem Levi.Relative.reflection_symmetry (ha : L.Relative M a) (hb : M.Relative N b)
    (hL : L.Standard) (hM : M.Standard) (hN : N.Standard) (hr : r ∈ L.pos) :
    ∃ s : Signed n, Reflects r s ∧ L.Symmetry a b s := by
  have hp := (Finset.mem_filter.mp hr).1
  obtain ⟨s, hv, hd⟩ := Coroot.reflection hp
  have hs : Reflects r s := by
    constructor
    · intro he
      exact Coroot.neg_not_pos hp (by simpa only [he, neg_zero] using hp)
    · intro x
      obtain ⟨c, he, hc⟩ := hd x
      rw [he, smul_smul, mul_comm _ c, hc]
  refine ⟨s, hs, fun x hx => (hs.act_eq_self_iff x).mpr (hx.2 r hr),
    preserves_coroots (fun _ => Coroot.act_sign hv),
    ha.image_returning_of_displacement hb hL hM hN hv hr ?_⟩
  intro x
  obtain ⟨c, he, _⟩ := hd x
  exact ⟨c, he⟩

/-- Any finite set invariant under the symmetries has split central sum. -/
theorem invariance : InvarianceStatement := by
  intro k n L M N hL hM hN a b ha hb
  have hg := ha.galois_symmetry hb hL hM hN
  have href := fun r (hr : r ∈ L.pos) => ha.reflection_symmetry hb hL hM hN hr
  refine ⟨hg, href, ?_⟩
  intro S hS
  refine ⟨Coroot.fixed_sum (hS _ hg), ?_⟩
  intro r hr
  obtain ⟨s, hs, hsym⟩ := href r hr
  exact (hs.act_eq_self_iff _).mp (Coroot.fixed_sum (hS s hsym))

end Langlands.Endoscopy.ClassicalTits
