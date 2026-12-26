import Langlands.Endoscopy.GenericIntertwining.SplitBCOccurrences
import Langlands.Endoscopy.GenericIntertwining.ClassicalTensorGeneratorsProof
import Langlands.Endoscopy.GenericIntertwining.ClassicalCentralBlocksProof
import Langlands.Endoscopy.Classical.TitsBlocksProof
import Langlands.Endoscopy.Classical.TitsSplitBCGeometryProof

/-! # The signed blocks of a split symplectic or odd orthogonal Levi -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight Correspondence Weil.Local Parameter CentralBlocks
open EvenOrthogonal (Cuts)
open SplitBC (Family blockPos middlePos)
open SplitBC.LeviBlocks BC.Intervals
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.SplitBC.PadicPoints Classical

universe u

namespace GLBlocks

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {b : Family} {c : Cuts n} {k : c.ends} {i : Fin n}

theorem slot_inside (c : Cuts n) (k : c.ends) (j : Fin (c.width k)) : Inside c k (slot c k j) := by
  have := start_lt c k
  have hj : j.val < k.val - c.start k := j.isLt
  change c.start k ≤ c.start k + j.val ∧ c.start k + j.val < k.val
  omega

theorem slot_injective (c : Cuts n) (k : c.ends) : Function.Injective (slot c k) := by
  intro j l e
  exact Fin.ext (Nat.add_left_cancel (show c.start k + j.val = c.start k + l.val from
    congrArg Fin.val e))

theorem exists_slot (hi : Inside c k i) : ∃ j, slot c k j = i := by
  obtain ⟨hl, hr⟩ := hi
  exact ⟨⟨i.val - c.start k, by rw [width_eq]; omega⟩, Fin.ext (Nat.add_sub_of_le hl)⟩

private theorem level_mem (b : Family) (c : Cuts n) :
    (BC.level b c).level ∈ (BC.level b c).splitCenter := by
  refine ⟨?_, fun _ hr => (Finset.mem_filter.mp hr).2⟩
  ext j
  simp [BC.level, Signed.identity, Signed.act]

theorem inside_of_nonzero (hi : coord (BC.level b c) i ≠ 0) : ∃ k, Inside c k i := by
  apply locate
  by_contra! hr
  apply hi
  funext x
  change x.val i = 0
  have he := residual b c i hr
  cases b with
  | sp =>
    have h := x.property.2 (axis i) (Finset.mem_filter.mpr
      ⟨Coroot.positive_iff.mpr (.inr (.inr (.inr ⟨rfl, i, rfl⟩))), by simp [axis, he]⟩)
    simpa [axis] using h
  | oddSO =>
    have h := x.property.2 (axis i + axis i) (Finset.mem_filter.mpr
      ⟨Coroot.positive_iff.mpr (.inr (.inr (.inl ⟨rfl, i, rfl⟩))),
        by simp [axis, add_dotProduct, he]⟩)
    simp only [axis, add_dotProduct, single_dotProduct, one_mul] at h
    omega

theorem coord_eq_iff_inside (b : Family) (hi : Inside c k i) (j : Fin n) :
    coord (BC.level b c) j = coord (BC.level b c) i ↔ Inside c k j := by
  rw [hi.same_iff b]
  refine ⟨fun h => congrFun h ⟨_, level_mem b c⟩, ?_⟩
  intro h
  funext x
  change x.val j = x.val i
  rcases lt_trichotomy j i with hji | rfl | hij
  · simpa [sub_dotProduct, axis, sub_eq_zero] using
      x.property.2 _ (BC.Transport.diff_mem hji h)
  · rfl
  · symm
    simpa [sub_dotProduct, axis, sub_eq_zero] using
      x.property.2 _ (BC.Transport.diff_mem hij h.symm)

theorem block_apply (b : Family) (hi : Inside c k i) (j : Fin n) :
    block (BC.level b c) i j = if Inside c k j then 1 else 0 := by
  have hn : coord (BC.level b c) j ≠ -coord (BC.level b c) i := by
    intro he
    have h : (BC.level b c).level j = -(BC.level b c).level i :=
      congrFun he ⟨_, level_mem b c⟩
    have hj := BC.Intervals.nonneg b c j
    have hl := hi.label b
    have hk := key_neg c k.property
    omega
  simp [block, hn, coord_eq_iff_inside b hi]

theorem block_eq_sum (b : Family) (hi : Inside c k i) :
    block (BC.level b c) i = ∑ j, axis (slot c k j) := by
  funext l
  rw [block_apply b hi, Finset.sum_apply]
  by_cases hl : Inside c k l
  · obtain ⟨j, rfl⟩ := exists_slot hl
    rw [ite_eq_left hl, Finset.sum_eq_single j]
    · simp [axis]
    · intro m _ hne
      have h : slot c k j ≠ slot c k m := (slot_injective c k).ne hne.symm
      simp [axis, h]
    · simp
  · rw [ite_eq_right hl]
    symm
    apply Finset.sum_eq_zero
    intro j _
    have h : l ≠ slot c k j := fun he => hl (he.symm ▸ slot_inside c k j)
    simp [axis, h]

private def entry (b : Family) {n : ℕ} (j : SplitBC.Index b n) : ClassicalTits.Coord (BC.kind b) n :=
  Fin.cast (by cases b <;> rfl) j

private theorem read_entry (F : PadicField.{u} p) (b : Family) (m : SplitBC.points b n F.Carrier)
    (j l : SplitBC.Index b n) :
    (BC.frame F b n).read m (entry b j) (entry b l) = m.val.val j l := by
  cases b <;> rfl

private theorem at_block (b : Family) (hi : Inside c k i) (l : c.ends) (j : Fin (c.width l)) :
    exponent (BC.kind b) (block (BC.level b c) i) (entry b (blockPos b c l j)) =
      if l = k then 1 else 0 := by
  have hj : (entry b (blockPos b c l j)).val < n := (slot c l j).isLt
  rw [exponent, dite_eq_left hj]
  change block (BC.level b c) i (slot c l j) = _
  rw [block_apply b hi]
  have h : Inside c k (slot c l j) ↔ l = k :=
    ⟨fun h => (slot_inside c l j).unique h, fun e => e ▸ slot_inside c l j⟩
  simp only [h]

private theorem at_middle (b : Family) (hi : Inside c k i) (j : SplitBC.Index b (n - c.last)) :
    exponent (BC.kind b) (block (BC.level b c) i) (entry b (middlePos b c j)) = 0 := by
  have hf : c.last ≤ (entry b (middlePos b c j)).val := Nat.le_add_right _ _
  have hr : c.last ≤ (entry b (middlePos b c j)).rev.val := by
    rw [Fin.val_rev]
    have he : (BC.kind b).dim n = SplitBC.size b (n - c.last) + 2 * c.last :=
      (show (BC.kind b).dim n = SplitBC.size b n by cases b <;> rfl).trans
        (size_eq b (SplitBC.last_le c))
    change c.last ≤ (BC.kind b).dim n - (c.last + j.val + 1)
    omega
  have hzero (x : Fin n) (hx : c.last ≤ x.val) : block (BC.level b c) i x = 0 := by
    rw [block_apply b hi, ite_eq_right (fun h => hx.not_gt h.lt_last)]
  unfold exponent
  split
  · exact hzero _ hf
  split
  · rw [hzero _ hr, neg_zero]
  · rfl

private theorem torus_entry (F : PadicField.{u} p) (b : Family) (x : Lattice n)
    (m : SplitBC.points b n F.Carrier)
    (hm : (BC.frame F b n).read m = torus (BC.kind b) F.Carrier x
      (Units.map (algebraMap F.Carrier F.Carrier).toMonoidHom (-1))) (j l : SplitBC.Index b n) :
    m.val.val j l = if j = l then (-1 : F.Carrier) ^ exponent (BC.kind b) x (entry b j) else 0 := by
  rw [← read_entry F, hm, torus, Matrix.diagonal_apply]
  have he : entry b j = entry b l ↔ j = l := by cases b <;> rfl
  simp [he]

/-- Evaluation at minus one under the block product has a single scalar GL
component. The smaller classical factor is the identity. -/
theorem read_scalar (F : PadicField.{u} p) (b : Family) (hi : Inside c k i) :
    (BC.frame F b n).read ((leviEquiv (b := b) (F := F.Carrier) c
      (Pi.mulSingle k (GeneralLinear.scalar (-1)), 1)).val) =
      torus (BC.kind b) F.Carrier (block (BC.level b c) i)
        (Units.map (algebraMap F.Carrier F.Carrier).toMonoidHom (-1)) := by
  let h := (BC.geometry F b n c).1
  let x : (BC.level b c).splitCenter := ⟨block (BC.level b c) i, block_mem _ _⟩
  let m : leviM b c F.Carrier := Frame.eval h x (-1)
  have hm := (Frame.represents_eval h x).1 (-1)
  have he := torus_entry F b (block (BC.level b c) i) m.val hm
  let E := leviEquiv (b := b) (F := F.Carrier) c
  have hs : E.symm m = (Pi.mulSingle k (GeneralLinear.scalar (-1)), 1) := by
    apply Prod.ext
    · funext l
      apply Units.ext
      ext j t
      change m.val.val.val (blockPos b c l j) (blockPos b c l t) =
        ((Pi.mulSingle k (GeneralLinear.scalar (-1)) : c.Blocks F.Carrier) l).val j t
      simp only [he, (blockPos_injective' (b := b) c l).eq_iff, at_block b hi]
      by_cases hl : l = k
      · subst l
        simp [GeneralLinear.scalar, Matrix.scalar_apply, Matrix.diagonal_apply]
      · simp [hl, Matrix.one_apply]
    · apply Subtype.ext
      apply Units.ext
      ext j t
      change m.val.val.val (middlePos b c j) (middlePos b c t) =
        (1 : SplitBC.Mat b (n - c.last) F.Carrier) j t
      simp only [he, (middlePos_injective (b := b) c).eq_iff, at_middle b hi, zpow_zero,
        Matrix.one_apply]
  change (BC.frame F b n).read (E _).val = _
  rw [← hs, E.apply_symm_apply m]
  exact hm

end GLBlocks

/-- Apply the one-slot spanning argument with the actual standard Levi product. -/
theorem splitBCOccurrences : SplitBCOccurrencesStatement := by
  intro p hp F b n c cGL hGL L ψ e X V vA vM vN π W wA wM τ U uA uM σ h ρ w hw t ht i hi
  obtain ⟨k, hk⟩ := GLBlocks.inside_of_nonzero hi
  obtain ⟨φ, φ', hX, _, _, _, hφ⟩ := h.2.1 k i hk.1 hk.2
  have hcoord := ht k i hk.1 hk.2
  rw [hX, ← GLBlocks.block_eq_sum b hk] at hcoord
  let E := (leviEquiv (b := b) (F := F.Carrier) c).toMulEquiv.toMonoidHom
  have hspan := classicalTensorGenerators F cGL c.widthPNat k E π τ σ h.1
    (baseWeilEquiv F).toMulEquiv.toMonoidHom φ hφ ρ w hw t (block (BC.level b c) i)
    (.inl hcoord)
  refine ⟨E (Pi.mulSingle k (GeneralLinear.scalar (-1)), 1), F, cGL,
    GLBlocks.read_scalar F b hk, hGL, ?_⟩
  by_contra! hz
  exact top_ne_bot (hspan.symm.trans (Submodule.span_eq_bot.mpr hz))

end Langlands.Endoscopy.GenericIntertwining
