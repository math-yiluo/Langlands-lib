import Langlands.Covering.KazhdanPatterson.KPLeviVanishingGeometry
import Langlands.Covering.KazhdanPatterson.KPSupportMatrixCut
import Langlands.Representation.Geometric.WeylBlockLabels

/-! # Collecting the terminal coordinates of the source blocks -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open Geometric

section

variable {r : ℕ} (B : BlockShape r) (d : ℕ)
  (hd : 0 < d) (hsize : ∀ i, d ≤ B.size i)

/-- In each source block, split off the last `d` coordinates. A block of size `d`
is left whole. -/
def terminalBlockRefinement : BlockRefinement B := fun i =>
  if h : d < B.size i then
    BlockShape.ofPair (B.size i - d) d (Nat.sub_pos_of_lt h) hd (Nat.sub_add_cancel (hsize i))
  else
    CuspidalSupport.LeviAdmissibility.oneBlock (B.size i) (B.positive i)

private theorem terminalBlockSize_add (hsize : ∀ i, d ≤ B.size i) :
    (∑ i, (B.size i - d)) + B.length * d = r := by
  have h : (∑ i : Fin B.length, (B.size i - d + d)) = ∑ i, B.size i :=
    Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hsize i)
  rwa [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, B.sum_eq] at h

/-- The two-block shape obtained by collecting the prefixes and the terminal
pieces in separate blocks, with the terminal pieces in the second block. -/
def terminalBlockCollection (hB : 0 < B.length) (hpre : 0 < ∑ i, (B.size i - d)) : BlockShape r :=
  BlockShape.ofPair (∑ i, (B.size i - d)) (B.length * d) hpre (Nat.mul_pos hB hd)
    (terminalBlockSize_add B d hsize)

end

private def terminalSide {s : ℕ} (d : ℕ) (a : Fin s) : Fin 2 :=
  if a.val < s - d then 0 else 1

private theorem terminalSide_eq_zero {s : ℕ} {d : ℕ} (a : Fin s) :
    terminalSide d a = 0 ↔ a.val < s - d := by
  by_cases h : a.val < s - d <;> simp [terminalSide, h]

private theorem terminalSide_eq_one {s : ℕ} {d : ℕ} (a : Fin s) :
    terminalSide d a = 1 ↔ s - d ≤ a.val := by
  by_cases h : a.val < s - d <;> simp [terminalSide, h] <;> omega

private def terminalSideFiber {s : ℕ} (k : ℕ) (hs : k ≤ s) (j : Fin 2) :
    {a : Fin s // terminalSide k a = j} ≃ Fin (if j = 0 then s - k else k) := by
  by_cases hj : j = 0
  · subst j
    change {a : Fin s // terminalSide k a = 0} ≃ Fin (s - k)
    exact
      { toFun := fun a => ⟨a.val.val, (terminalSide_eq_zero a.val).mp a.property⟩
        invFun := fun b =>
          ⟨⟨b.val, lt_of_lt_of_le b.isLt (Nat.sub_le s k)⟩, (terminalSide_eq_zero _).mpr b.isLt⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  · have hj' : j = 1 := by omega
    subst j
    change {a : Fin s // terminalSide k a = 1} ≃ Fin k
    refine
      { toFun := fun a => ⟨a.val.val - (s - k), ?_⟩
        invFun := fun b => ⟨⟨s - k + b.val, ?_⟩, (terminalSide_eq_one _).mpr (Nat.le_add_right _ _)⟩
        left_inv := ?_
        right_inv := ?_ }
    · have ha := a.val.isLt
      have hside := (terminalSide_eq_one a.val).mp a.property
      omega
    · have hb := b.isLt
      omega
    · intro a
      have ha := (terminalSide_eq_one a.val).mp a.property
      apply Subtype.ext
      apply Fin.ext
      dsimp
      omega
    · intro b
      apply Fin.ext
      dsimp
      omega

variable {r : ℕ} (B : BlockShape r) (d : ℕ)
  (hd : 0 < d) (hsize : ∀ i, d ≤ B.size i)

/-- The first label is given to the prefix and the second label to the last `d`
coordinates of each source block. -/
def terminalBlockLabel (a : Fin r) : Fin 2 :=
  terminalSide d (B.indexEquiv.symm a).2

private theorem terminalBlockLabel_index (i : Fin B.length) (a : Fin (B.size i)) :
    terminalBlockLabel B d (B.index i a) = terminalSide d a := by
  change terminalSide d (B.indexEquiv.symm (B.indexEquiv ⟨i, a⟩)).2 = terminalSide d a
  rw [Equiv.symm_apply_apply]

theorem terminalBlockLabel_index_eq_one (i : Fin B.length) (a : Fin (B.size i)) :
    terminalBlockLabel B d (B.index i a) = 1 ↔ B.size i - d ≤ a.val := by
  rw [terminalBlockLabel_index, terminalSide_eq_one]

private def terminalBlockLabelFiber (j : Fin 2) :
    {a : Fin r // terminalBlockLabel B d a = j} ≃
      Σ i : Fin B.length, Fin (if j = 0 then B.size i - d else d) :=
  (B.indexEquiv.symm.subtypeEquiv
    (q := fun a => terminalSide d a.2 = j) (fun _ => Iff.rfl)).trans
    ((show {a : B.Index // terminalSide d a.2 = j} ≃
        Σ i : Fin B.length, {a : Fin (B.size i) // terminalSide d a = j} from
      { toFun := fun a => ⟨a.val.1, ⟨a.val.2, a.property⟩⟩
        invFun := fun a => ⟨⟨a.1, a.2.val⟩, a.2.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }).trans
      (Equiv.sigmaCongrRight fun i => terminalSideFiber d (hsize i) j))

theorem isAdmissibleBlockLabeling_terminalBlockLabel
    (hB : 0 < B.length) (hpre : 0 < ∑ i, (B.size i - d)) :
    IsAdmissibleBlockLabeling B (terminalBlockCollection B d hd hsize hB hpre)
      (terminalBlockLabel B d) := by
  classical
  constructor
  · intro i a b hab
    simp only [terminalBlockLabel_index, terminalSide]
    by_cases ha : a.val < B.size i - d <;> by_cases hb : b.val < B.size i - d
    · simp [ha, hb]
    · simp [ha, hb]
    · exact (ha (lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hab) hb)).elim
    · simp [ha, hb]
  · intro j
    change Fin 2 at j
    change (Finset.univ.filter fun a : Fin r => terminalBlockLabel B d a = j).card =
      (terminalBlockCollection B d hd hsize hB hpre).size j
    rw [← Fintype.card_subtype (fun a => terminalBlockLabel B d a = j),
      Fintype.card_congr (terminalBlockLabelFiber B d hsize j), Fintype.card_sigma]
    fin_cases j <;> simp [terminalBlockCollection]

private theorem blockIndex_terminalBlockRefinement_iff (i : Fin B.length)
    (a b : Fin (B.size i)) :
    blockIndex (terminalBlockRefinement B d hd hsize i) a =
        blockIndex (terminalBlockRefinement B d hd hsize i) b ↔
      terminalSide d a = terminalSide d b := by
  by_cases h : d < B.size i
  · rw [terminalBlockRefinement, dite_eq_left h, blockIndex_ofPair_eq_iff]
    simp only [terminalSide]
    by_cases ha : a.val < B.size i - d <;> by_cases hb : b.val < B.size i - d <;>
      simp [ha, hb]
  · have hs : B.size i - d = 0 := by omega
    rw [terminalBlockRefinement, dite_eq_right h]
    exact iff_of_true (Subsingleton.elim (α := Fin 1) _ _) (by simp [terminalSide, hs])

theorem blockIndex_terminalBlockFlatten_iff (a b : Fin r) :
    blockIndex (B.flatten (terminalBlockRefinement B d hd hsize)) a =
        blockIndex (B.flatten (terminalBlockRefinement B d hd hsize)) b ↔
      blockIndex B a = blockIndex B b ∧ terminalBlockLabel B d a = terminalBlockLabel B d b := by
  obtain ⟨⟨i, x⟩, rfl⟩ := B.indexEquiv.surjective a
  obtain ⟨⟨j, y⟩, rfl⟩ := B.indexEquiv.surjective b
  change blockIndex _ (B.index i x) = blockIndex _ (B.index j y) ↔
    blockIndex B (B.index i x) = blockIndex B (B.index j y) ∧
      terminalBlockLabel B d (B.index i x) = terminalBlockLabel B d (B.index j y)
  by_cases hij : i = j
  · subst j
    simp only [ProductLeviMinimalIndex.blockIndex_flatten_index_eq_iff, blockIndex_index,
      true_and, terminalBlockLabel_index, blockIndex_terminalBlockRefinement_iff]
  · simp [ProductLeviMinimalIndex.blockIndex_flatten_index_ne B _ hij, hij]

private theorem kpBlock_leviRootSubsetEquiv_iff (S : BlockShape r) (a b : Fin r) :
    kpBlock (BlockShape.leviRootSubsetEquiv r S) a =
        kpBlock (BlockShape.leviRootSubsetEquiv r S) b ↔
      blockIndex S a = blockIndex S b :=
  Iff.of_eq (congrArg (fun T => blockIndex T a = blockIndex T b)
    (kpRootShape_leviRootSubsetEquiv r S))

/-- The unique minimal permutation with these labels has source intersection
equal to the Levi of the terminal refinement. -/
theorem exists_minimalRepresentative_terminalBlockCollection
    (hB : 0 < B.length) (hpre : 0 < ∑ i, (B.size i - d)) :
    let C := terminalBlockCollection B d hd hsize hB hpre
    ∃ w : Equiv.Perm (Fin r), IsMinimalRepresentative B C w ∧
      (∀ a, blockIndex C (w a) = terminalBlockLabel B d a) ∧
      vanishingRoots (BlockShape.leviRootSubsetEquiv r B) (BlockShape.leviRootSubsetEquiv r C) w =
        BlockShape.leviRootSubsetEquiv r (B.flatten (terminalBlockRefinement B d hd hsize)) := by
  intro C
  obtain ⟨w, ⟨hw, hlabel⟩, _⟩ :=
    (isAdmissibleBlockLabeling_terminalBlockLabel B d hd hsize hB hpre).existsUnique_minimalRepresentative
  refine ⟨w, hw, hlabel, ?_⟩
  let I := BlockShape.leviRootSubsetEquiv r B
  let J := BlockShape.leviRootSubsetEquiv r C
  let L := BlockShape.leviRootSubsetEquiv r (B.flatten (terminalBlockRefinement B d hd hsize))
  have hw' : IsMinimalRepresentative (kpRootShape r I) (kpRootShape r J) w := by
    simpa only [I, J, kpRootShape_leviRootSubsetEquiv] using hw
  change vanishingRoots I J w = L
  apply Finset.ext
  intro c
  simp only [← kpBlock_root_eq_iff]
  rw [kpBlock_vanishingRoots_iff hw']
  simp only [I, J, L, kpBlock_leviRootSubsetEquiv_iff]
  have hl (a b : Fin r) :
      blockIndex C (w a) = blockIndex C (w b) ↔
        terminalBlockLabel B d a = terminalBlockLabel B d b :=
    ⟨fun h => (hlabel a).symm.trans (h.trans (hlabel b)),
      fun h => (hlabel a).trans (h.trans (hlabel b).symm)⟩
  rw [hl]
  exact (blockIndex_terminalBlockFlatten_iff B d hd hsize (rootLow c) (rootHigh c)).symm

end Langlands.KazhdanPatterson
