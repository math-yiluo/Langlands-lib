import Langlands.Endoscopy.Classical.TitsUnitaryRange
import Langlands.Endoscopy.Classical.TitsUnitaryProof
import Langlands.Endoscopy.Classical.TitsBCClassificationProof
import Langlands.Endoscopy.Classical.TitsBlocksProof

/-! # The unitary based Weyl actions on paired blocks -/

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits.Unitary

open EvenOrthogonal (Cuts)
open SplitBC (Family size)
open BC (kind)
open BC.Transporter (I idx lab not_linear)

variable {b : Family} {n : ℕ} {c d : Cuts n} {u v : Signed n} {a z : Signed (size b n)}

namespace Paired

/-- Identify the coordinates for the signed row formula with the absolute indices. -/
private def indices (b : Family) (n : ℕ) : I b n ≃ Fin (size b n) :=
  (Fin.castOrderIso (BC.Transporter.dim_size b n)).toEquiv

private theorem idx_surjective (b : Family) (n : ℕ) :
    Function.Surjective (idx (b := b) (n := n)) :=
  (indices b n).surjective

private theorem idx_rev (i : I b n) : idx i.rev = (idx i).rev := by cases b <;> rfl

/-- The row formula on the initial half determines every absolute coordinate. -/
theorem row_eq (h : Paired b u a) (i : I b n) :
    a.perm (idx i) = idx (row (kind b) u i) := by
  have first (j : Fin n) : a.perm (idx (left (kind b) j)) =
      idx (row (kind b) u (left (kind b) j)) := by
    rw [row_left, apply_ite idx, idx_rev]
    exact h.2.2 j
  rcases coord_cases _ i with ⟨j, rfl⟩ | ⟨hk, j, rfl⟩ | ⟨hi, hi'⟩
  · exact first j
  · rw [idx_rev, h.2.1, first, row_left, row_rev_left _ hk]
    split <;> simp [idx_rev]
  · have hm : (idx i).rev = idx i := by rw [← idx_rev, BC.Transporter.mid_fixed i hi hi']
    have hm' := h.2.1 (idx i)
    rw [hm] at hm'
    rw [row_middle _ _ _ hi hi']
    rw [Fin.ext_iff, Fin.val_rev] at hm hm'
    apply Fin.ext
    omega

private theorem of_row (ha : a.valid .linear)
    (h : ∀ i : I b n, a.perm (idx i) = idx (row (kind b) u i)) : Paired b u a := by
  refine ⟨ha, ?_, ?_⟩
  · intro j
    obtain ⟨i, rfl⟩ := idx_surjective b n j
    have hr : row (kind b) u i.rev = (row (kind b) u i).rev := BC.Transporter.rev_perm b u i
    rw [← idx_rev, h, h, hr, idx_rev]
  · intro j
    have he := h (left (kind b) j)
    rw [row_left, apply_ite idx, idx_rev] at he
    exact he

theorem signed_unique (h : Paired b u a) (h' : Paired b v a) : u = v := by
  apply BC.Transporter.signed_injective b
  intro i
  exact (indices b n).injective ((h.row_eq i).symm.trans (h'.row_eq i))

theorem absolute_unique (h : Paired b u a) (h' : Paired b u z) : a = z := by
  refine Signed.ext (Equiv.ext fun j => ?_) (funext fun i => (h.1 rfl i).trans (h'.1 rfl i).symm)
  obtain ⟨i, rfl⟩ := idx_surjective b n j
  exact (h.row_eq i).trans (h'.row_eq i).symm

/-- Restrict a relative type A permutation to the reversal pairs. -/
theorem of_relative (ha : (level b c).Relative (level b d) a) : ∃ u, Paired b u a := by
  let e := indices b n
  let P := e.trans (a.perm.trans e.symm)
  have hp (i : I b n) : idx (P i) = a.perm (idx i) := e.apply_symm_apply _
  have hr (i : I b n) : P i.rev = (P i).rev := by
    apply e.injective
    change idx (P i.rev) = idx (P i).rev
    rw [hp, idx_rev, relative_rev ha, idx_rev, hp]
  obtain ⟨u, hu⟩ := BC.Transporter.signed_of_rev P hr
  exact ⟨u, of_row ha.1 fun i => by rw [hu, hp]⟩

/-- Extend a signed permutation by applying its row formula to both halves. -/
theorem exists_absolute (b : Family) (u : Signed n) : ∃ a, Paired b u a := by
  let e := indices b n
  let P := BC.Transporter.perm (not_linear b) u
  refine ⟨⟨e.symm.trans (P.trans e), fun _ => false⟩, of_row (fun _ _ => rfl) ?_⟩
  intro i
  change e (P (e.symm (e i))) = e (P i)
  rw [e.symm_apply_apply]

/-! ### Comparison of the two positive Levi systems -/

private theorem diff_mem (c : Cuts n) (i j : I b n) :
    axis (idx i) - axis (idx j) ∈ (level b c).pos ↔ lab b c i = lab b c j ∧ i < j := by
  rw [Levi.pos, Finset.mem_filter, BC.Transporter.lab_eq, BC.Transporter.lab_eq]
  simp only [sub_dotProduct, axis, single_dotProduct, one_mul, level, sub_eq_zero, neg_inj]
  constructor
  · rintro ⟨hp, he⟩
    have h := Coroot.height_pos hp
    simp only [sub_dotProduct, single_dotProduct, one_mul, idx] at h
    exact ⟨he, by change i.val < j.val; omega⟩
  · rintro ⟨he, hij⟩
    exact ⟨Coroot.positive_iff.mpr (.inl ⟨idx i, idx j, hij, rfl⟩), he⟩

private theorem pos_diff {r : Lattice (size b n)} (hr : r ∈ (level b c).pos) :
    ∃ i j : I b n, r = axis (idx i) - axis (idx j) := by
  have hp := (Finset.mem_filter.mp hr).1
  simp only [positive, Finset.mem_image] at hp
  obtain ⟨⟨x, y⟩, _, rfl⟩ := hp
  obtain ⟨i, rfl⟩ := idx_surjective b n x
  obtain ⟨j, rfl⟩ := idx_surjective b n y
  exact ⟨i, j, rfl⟩

private theorem act_diff (h : Paired b u a) (i j : I b n) :
    a.act (axis (idx i) - axis (idx j)) =
      axis (idx (row (kind b) u i)) - axis (idx (row (kind b) u j)) := by
  simp only [map_sub, Coroot.act_axis, h.1 rfl, Bool.false_eq_true, ↓reduceIte, h.row_eq]

/-- Equal-label pairs, with their order, test both relative conditions. -/
theorem relative_iff (h : Paired b u a) :
    (level b c).Relative (level b d) a ↔ (BC.level b c).Relative (BC.level b d) u := by
  constructor
  · intro ha
    apply BC.Transporter.relative_of_order
    · intro i j he hij
      have ht := ha.act_mem_pos_iff.mpr ((diff_mem c i j).mpr ⟨he, hij⟩)
      rw [h.act_diff, diff_mem] at ht
      exact ht.2
    · intro i j
      simp only [BC.Transporter.lab_eq, ← h.row_eq]
      exact relative_labels ha _ _
  · intro hu
    refine ⟨h.1, ?_, ?_⟩
    · intro x
      funext j
      obtain ⟨i, rfl⟩ := a.perm.surjective j
      have apply_perm (y : Lattice (size b n)) (k : Fin (size b n)) :
          a.act y (a.perm k) = y k := by simp [Signed.act, h.1 rfl]
      rw [apply_perm]
      change -x i.rev = -a.act x (a.perm i).rev
      rw [← h.2.1, apply_perm]
    · have maps {s t : Cuts n} {w : Signed n}
          (hw : (BC.level b s).Relative (BC.level b t) w) (i j : I b n)
          (hr : axis (idx i) - axis (idx j) ∈ (level b s).pos) :
          axis (idx (row (kind b) w i)) - axis (idx (row (kind b) w j)) ∈ (level b t).pos := by
        obtain ⟨he, hij⟩ := (diff_mem s i j).mp hr
        exact (diff_mem t _ _).mpr ⟨BC.Transporter.relative_labels hw i j he,
          BC.Transporter.relative_order hw i j he hij⟩
      apply Finset.Subset.antisymm
      · apply Finset.image_subset_iff.mpr
        intro r hr
        obtain ⟨i, j, rfl⟩ := pos_diff hr
        rw [h.act_diff]
        exact maps hu i j hr
      · intro r hr
        obtain ⟨i, j, rfl⟩ := pos_diff hr
        refine Finset.mem_image.mpr ⟨_, maps (BC.Transporter.relative_inverse hu) i j hr, ?_⟩
        have inv (k : I b n) : row (kind b) u (row (kind b) u.inverse k) = k :=
          (BC.Transporter.perm (not_linear b) u).apply_symm_apply k
        rw [h.act_diff, inv, inv]

end Paired

/-- The absolute based maps in both unitary sizes are classified by signed GL blocks. -/
theorem rangeStatement : RangeStatement := by
  intro b n c d
  obtain ⟨from_signed, from_block, relative⟩ := BC.rangeStatement b n c d
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨u, hu⟩ := Paired.of_relative ha
    obtain ⟨B, hB, unique⟩ := from_signed u (hu.relative_iff.mp ha)
    refine ⟨B, ⟨u, hB, hu⟩, ?_⟩
    rintro C ⟨v, hC, hv⟩
    exact unique C (hv.signed_unique hu ▸ hC)
  · intro B
    obtain ⟨u, hB, unique⟩ := from_block B
    obtain ⟨a, hu⟩ := Paired.exists_absolute b u
    refine ⟨a, ⟨u, hB, hu⟩, ?_⟩
    rintro z ⟨v, hv, hz⟩
    exact Paired.absolute_unique (unique v hv ▸ hz) hu
  · rintro B a ⟨u, hB, hu⟩
    exact hu.relative_iff.mpr (relative B u hB)

end Langlands.Endoscopy.ClassicalTits.Unitary
