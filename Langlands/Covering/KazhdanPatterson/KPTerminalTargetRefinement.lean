import Langlands.Covering.KazhdanPatterson.KPTerminalBlockWeyl

/-! # The right refinement in the terminal-block Jacquet cut -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open Geometric
open CuspidalSupport (ConjugatesLevi blockMap)
open CuspidalSupport.TotalConjugatingCount
open ProductLeviMinimalIndex (blockIndex_eq_flatten blockIndex_flatten_index)

variable {r : ℕ} (B : BlockShape r) (d : ℕ)
  (hd : 0 < d) (hsize : ∀ i, d ≤ B.size i)

private def terminalPieceCoordinate (i : Fin B.length) : Fin (B.size i) :=
  ⟨B.size i - d, Nat.sub_lt (B.positive i) hd⟩

/-- The terminal block in the refinement of each source block. -/
def terminalPieceIndex (i : Fin B.length) :
    Fin ((terminalBlockRefinement B d hd hsize i).length) :=
  blockIndex (terminalBlockRefinement B d hd hsize i) (terminalPieceCoordinate B d hd i)

theorem terminalPieceIndex_size (i : Fin B.length) :
    (terminalBlockRefinement B d hd hsize i).size (terminalPieceIndex B d hd hsize i) = d := by
  let a := terminalPieceCoordinate B d hd i
  have ha : B.size i - d ≤ a.val := le_rfl
  change (fun U : BlockShape (B.size i) => U.size (blockIndex U a))
    (terminalBlockRefinement B d hd hsize i) = d
  by_cases h : d < B.size i
  · rw [terminalBlockRefinement, dite_eq_left h]
    dsimp only
    rw [(blockIndex_ofPair_eq_one_iff _ _ _ a).mpr ha]
    rfl
  · rw [terminalBlockRefinement, dite_eq_right h]
    exact le_antisymm (Nat.le_of_not_gt h) (hsize i)

variable (hB : 0 < B.length) (hpre : 0 < ∑ i, (B.size i - d))

local notation "C" => terminalBlockCollection B d hd hsize hB hpre
local notation "S" => terminalBlockRefinement B d hd hsize

/-- The target intersection refines the collection shape. Each block on the right
corresponds to a terminal source block and has size `d`. -/
theorem exists_targetRefinement_terminalBlockCollection {F : Type*} [Field F]
    (w : Equiv.Perm (Fin r)) (hw : IsMinimalRepresentative B C w)
    (hlabel : ∀ a, blockIndex C (w a) = terminalBlockLabel B d a)
    (hsource : vanishingRoots (BlockShape.leviRootSubsetEquiv r B)
      (BlockShape.leviRootSubsetEquiv r C) w =
        BlockShape.leviRootSubsetEquiv r (B.flatten S)) :
    ∃ T : BlockRefinement C,
      (C).flatten T = kpRootShape r (conjugateRoots
        (vanishingRoots (BlockShape.leviRootSubsetEquiv r B)
          (BlockShape.leviRootSubsetEquiv r C) w) w) ∧
      ConjugatesLevi (F := F) (B.flatten S) ((C).flatten T) w ∧
      ∀ j : Fin ((T (1 : Fin 2)).length),
        (T (1 : Fin 2)).size j = d ∧
        ∃ i : Fin B.length, blockMap (B.flatten S) ((C).flatten T) w
            (B.flattenBlockEquiv S ⟨i, terminalPieceIndex B d hd hsize i⟩) =
          (C).flattenBlockEquiv T ⟨(1 : Fin 2), j⟩ := by
  let I := BlockShape.leviRootSubsetEquiv r B
  let J := BlockShape.leviRootSubsetEquiv r C
  let A := vanishingRoots I J w
  let L := conjugateRoots A w
  let Q := kpRootShape r L
  have hw' : IsMinimalRepresentative (kpRootShape r I) (kpRootShape r J) w := by
    simpa only [I, J, kpRootShape_leviRootSubsetEquiv] using hw
  have hA : kpRootShape r A = B.flatten S :=
    (congrArg (kpRootShape r) hsource).trans (kpRootShape_leviRootSubsetEquiv _ _)
  have hQC : blockWeyl Q ≤ blockWeyl C := by
    intro v hv a
    have h : kpBlock J (v a) = kpBlock J a :=
      kpBlock_eq_of_subset conjugateRoots_vanishingRoots_subset (hv a)
    exact (Iff.of_eq (congrArg (fun U => blockIndex U (v a) = blockIndex U a)
      (kpRootShape_leviRootSubsetEquiv _ _))).mp h
  obtain ⟨T, hT⟩ := Aubert.exists_refinement_of_cuts_subset C Q
    ((blockWeyl_le_iff_cuts_subset C Q).mp hQC)
  have hc : ConjugatesLevi (F := F) (B.flatten S) ((C).flatten T) w := by
    apply (conjugatesLevi_iff _ _ _).mpr
    intro a b
    have h := kpBlock_conjugateRoots_iff (isMinimalRepresentative_vanishingRoots hw')
      blocksInto_vanishingRoots (w a) (w b)
    have h' : blockIndex Q (w a) = blockIndex Q (w b) ↔ kpBlock A a = kpBlock A b := by
      simpa only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] using h
    exact ((Iff.of_eq (congrArg (fun U => blockIndex U a = blockIndex U b) hA)).symm.trans
      h'.symm).trans (Iff.of_eq (congrArg
        (fun U => blockIndex U (w a) = blockIndex U (w b)) hT.symm))
  refine ⟨T, hT, hc, fun j => ?_⟩
  let k := (C).flattenBlockEquiv T ⟨(1 : Fin 2), j⟩
  obtain ⟨l, hl⟩ := blockMap_surjective hc k
  obtain ⟨i, a, ha⟩ := index_surjective B ((B.flatten S).index l ⟨0, (B.flatten S).positive l⟩)
  have hsrc : blockIndex (B.flatten S) (B.index i a) = l := by
    rw [ha, blockIndex_index]
  have hdest : blockIndex ((C).flatten T) (w (B.index i a)) = k := by
    rw [blockIndex_apply hc, hsrc, hl]
  have hright : blockIndex C (w (B.index i a)) = (1 : Fin 2) := by
    rw [blockIndex_eq_flatten C T, hdest]
    exact congrArg Sigma.fst (((C).flattenBlockEquiv T).symm_apply_apply ⟨(1 : Fin 2), j⟩)
  let x := terminalPieceCoordinate B d hd i
  have hx : terminalBlockLabel B d (B.index i x) = 1 :=
    (terminalBlockLabel_index_eq_one B d i x).mpr le_rfl
  have hlabel' : terminalBlockLabel B d (B.index i a) = 1 :=
    (hlabel _).symm.trans hright
  have hl' : l = B.flattenBlockEquiv S ⟨i, terminalPieceIndex B d hd hsize i⟩ := by
    have h := (blockIndex_terminalBlockFlatten_iff B d hd hsize (B.index i a) (B.index i x)).mpr
      ⟨(blockIndex_index B i a).trans (blockIndex_index B i x).symm, hlabel'.trans hx.symm⟩
    rw [hsrc, blockIndex_flatten_index] at h
    exact h
  refine ⟨?_, i, hl' ▸ hl⟩
  calc
    (T (1 : Fin 2)).size j = ((C).flatten T).size k :=
      ((C).flatten_size_flattenBlockEquiv T ⟨(1 : Fin 2), j⟩).symm
    _ = (B.flatten S).size l := by rw [← hl, size_blockMap hc]
    _ = d := by rw [hl', B.flatten_size_flattenBlockEquiv, terminalPieceIndex_size]

end Langlands.KazhdanPatterson
