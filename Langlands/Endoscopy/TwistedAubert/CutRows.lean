import Langlands.Endoscopy.TwistedAubert.RowCuts
import Langlands.Representation.Geometric.BlockShapeCutIndex
import Langlands.Group.GL.BlockLeviPart

/-! # The paired rows of the standard Levi at a stable cut -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open GeneralLinear Finset Geometric
open scoped Classical
variable {n r : ℕ}

namespace RowOrbits

variable (C : BlockShape n)

theorem cut_offset (j : Fin (C.length - 1)) :
    (C.cutCoordinate j).val + 1 = C.blockOffset (j.val + 1) := by
  have h := C.positive (C.cutLeftBlock j)
  change (C.index (C.cutLeftBlock j) ⟨C.size (C.cutLeftBlock j) - 1, by omega⟩).val + 1 =
    C.blockOffset ((C.cutLeftBlock j).val + 1)
  rw [C.val_index_eq_blockOffset,C.blockOffset_succ (C.cutLeftBlock j).isLt]
  change _ + (C.size (C.cutLeftBlock j) - 1) + 1 = _ + C.size (C.cutLeftBlock j)
  omega

theorem reverse_cut (j : Fin (C.length - 1)) :
    C.reverse.cutCoordinate j.rev = roots n (C.cutCoordinate j) := by
  have hj : j.rev.val + 1 ≤ C.length := by omega
  have hr := C.blockOffset_reverse_add _ hj
  rw [show C.length - (j.rev.val + 1) = j.val + 1 by rw [Fin.val_rev]; omega,
    ← cut_offset C] at hr
  have he : (C.reverse.cutCoordinate j.rev).val + 1 = C.reverse.blockOffset (j.rev.val + 1) :=
    cut_offset C.reverse j.rev
  apply Fin.ext
  change _ = (C.cutCoordinate j).rev.val
  rw [Fin.val_rev]
  omega

theorem reverse_cuts : C.reverse.cuts = TwistedAubert.reflect C.cuts := by
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj⟩ := C.reverse.cutBlockEquiv.surjective ⟨i,hi⟩
    refine mem_map.mpr ⟨_,C.cutCoordinate_mem j.rev,?_⟩
    change roots n (C.cutCoordinate j.rev) = i
    refine (reverse_cut C j.rev).symm.trans ?_
    have he : C.reverse.cutCoordinate j = i := congrArg Subtype.val hj
    exact (congrArg C.reverse.cutCoordinate (Fin.rev_rev j)).trans he
  · intro hi
    obtain ⟨k,hk,rfl⟩ := mem_map.mp hi
    obtain ⟨j,hj⟩ := C.cutBlockEquiv.surjective ⟨k,hk⟩
    have he : C.cutCoordinate j = k := congrArg Subtype.val hj
    change roots n k ∈ C.reverse.cuts
    rw [← he,← reverse_cut]
    exact C.reverse.cutCoordinate_mem j.rev

variable {C}

theorem symmetric (hs : TwistedAubert.reflect C.cuts = C.cuts) : C.reverse = C :=
  BlockShape.cuts_injective ((reverse_cuts C).trans hs)

theorem block_rev (h : C.reverse = C) (a : Fin n) :
    blockIndex C a.rev = (blockIndex C a).rev := by
  apply Fin.ext
  have he := congrArg (fun A : BlockShape n => (A.coordinateBlock a.rev).val) h
  exact he.symm.trans (congrArg Fin.val (C.coordinateBlock_reverse_rev a))

theorem size_rev (h : C.reverse = C) (a : Fin C.length) : C.size a.rev = C.size a := by
  have he := congrArg (fun A : BlockShape n =>
    if ha : a.val < A.length then A.size ⟨a.val,ha⟩ else 0) h
  simpa only [BlockShape.reverse_length, a.isLt, ↓reduceDIte, Fin.eta,
    BlockShape.reverse_size] using he

theorem cut_rev (h : C.reverse = C) (j : Fin (C.length - 1)) :
    C.cutCoordinate j.rev = roots n (C.cutCoordinate j) := by
  rw [← reverse_cut]
  apply Fin.ext
  apply Nat.add_right_cancel (m := 1)
  exact (cut_offset C j.rev).trans
    ((congrArg (fun A : BlockShape n => A.blockOffset (j.rev.val + 1)) h.symm).trans
      (cut_offset C.reverse j.rev).symm)

variable (t : ℕ)

/-- A row has its distance from the nearest end and a choice of side,
except for a possible middle row. -/
def label (i : Fin t) : Row (t/2) :=
  if h : i.val < t/2 then some (⟨i.val,h⟩,true)
  else if h : i.rev.val < t/2 then some (⟨i.rev.val,h⟩,false)
  else none

private def decode : Row (t/2) → ℕ
  | none => t/2
  | some (j,true) => j.val
  | some (j,false) => t - (j.val + 1)

private theorem decode_label (i : Fin t) : decode t (label t i) = i.val := by
  have hr := Fin.val_rev i
  unfold label
  split_ifs <;> simp only [decode,Fin.val_rev] <;> omega

theorem label_rev (i : Fin t) : label t i.rev = Row.flip (label t i) := by
  have hr := Fin.val_rev i
  unfold label
  rw [Fin.rev_rev]
  split_ifs <;> first | rfl | omega

def near (j : Fin (t/2)) : Fin t := ⟨j.val, by omega⟩

theorem label_near (j : Fin (t/2)) : label t (near t j) = some (j,true) := by
  rw [label,dite_eq_left (show (near t j).val < t/2 from j.isLt)]
  rfl

/-- Reflection on all blocks, allowing both parities of the block count. -/
def standard (h : C.reverse = C) : RowOrbits C Fin.revPerm (C.length/2) where
  index := ⟨label C.length,fun i j e => Fin.ext <| by
    rw [← decode_label _ i, e, decode_label]⟩
  pair j b := by
    cases b with
    | true => exact ⟨_, label_near _ j⟩
    | false =>
      refine ⟨(near C.length j).rev,?_⟩
      change label C.length (near C.length j).rev = _
      rw [label_rev,label_near]
      rfl
  reflect := label_rev _
  size := size_rev h

variable (C)

def nearCut (j : Fin (C.length/2)) : Fin (C.length - 1) := ⟨j.val, by omega⟩

def leftBoundary : Fin (C.length/2) ↪ Fin (n-1) where
  toFun j := C.cutCoordinate (nearCut C j)
  inj' := fun _ _ he => Fin.ext (congrArg (@Fin.val (C.length-1))
    (C.cutCoordinate_strictMono.injective he))

theorem leftBoundary_strict : StrictMono (leftBoundary C) :=
  fun _ _ he => C.cutCoordinate_strictMono (show nearCut C _ < nearCut C _ from he)

variable {C}

theorem leftCuts_eq (h : C.reverse = C) : leftCuts C.cuts = univ.map (leftBoundary C) := by
  ext i
  constructor
  · intro hi
    obtain ⟨hi,hle⟩ := mem_filter.mp hi
    obtain ⟨j,hj⟩ := C.cutBlockEquiv.surjective ⟨i,hi⟩
    have he : C.cutCoordinate j = i := congrArg Subtype.val hj
    rw [← he, ← cut_rev h, C.cutCoordinate_strictMono.le_iff_le] at hle
    have := Fin.val_rev j
    refine mem_map.mpr ⟨⟨j.val,by omega⟩,mem_univ _,he⟩
  · intro hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    refine mem_filter.mpr ⟨C.cutCoordinate_mem (nearCut C j),?_⟩
    change C.cutCoordinate (nearCut C j) ≤ roots n (C.cutCoordinate (nearCut C j))
    rw [← cut_rev h,C.cutCoordinate_strictMono.le_iff_le]
    change j.val ≤ (nearCut C j).rev.val
    rw [Fin.val_rev]
    change j.val ≤ C.length - 1 - (j.val + 1)
    omega

theorem mass_near (h : C.reverse = C) (j : Fin (C.length/2)) :
    mass (A := C) (standard h).index (some (j,true)) = C.size (near C.length j) := by
  rw [← (standard h).mass_index (near C.length j)]
  exact congrArg (mass (A := C) (standard h).index) (label_near _ j).symm

theorem through_near (h : C.reverse = C) (j : Fin (C.length/2)) :
    through (fun k => mass (A := C) (standard h).index (some (k,true))) j =
      C.blockOffset (j.val+1) := by
  unfold through BlockShape.blockOffset
  rw [← sum_filter]
  apply sum_bij (fun k _ => k.val)
  · intro k hk
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hk).2)
  · intro k _ l _ he
    exact Fin.ext he
  · intro a ha
    have ha' := mem_range.mp ha
    exact ⟨⟨a, by omega⟩,mem_filter.mpr ⟨mem_univ _,Nat.le_of_lt_succ ha'⟩,rfl⟩
  · intro k _
    rw [mass_near, dite_eq_left (show k.val < C.length by omega)]
    rfl

theorem standard_fits (h : C.reverse = C) : (standard h).FitsCut C.cuts := by
  have hc : (leftCuts C.cuts).card = C.length/2 := by simp [leftCuts_eq h]
  have he : ⇑(leftBoundary C) = ⇑((leftCuts C.cuts).orderEmbOfFin hc) :=
    orderEmbOfFin_unique hc (fun j => by
      rw [leftCuts_eq h]
      exact mem_map.mpr ⟨j,mem_univ _,rfl⟩) (leftBoundary_strict C)
  refine ⟨hc,fun j => ?_⟩
  rw [← congrFun he j,through_near]
  exact cut_offset C (nearCut C j)

end RowOrbits

namespace ColumnOrbits
open Aubert.ActualCutComplex
variable {B : BlockShape n} {P : PairSizes n r}
    {σ : Equiv.Perm (Fin B.length)} (L : ColumnOrbits B σ P)

/-- The fixed whole-column Weyl representatives for the standard Levi of
a stable cut, with the long permutation on the target coordinates. -/
def fixedStandard (s : Cuts n) (hs : reflect s = s) (u : Equiv.Perm (Fin n))
    (hu : ∀ a, blockIndex B (u a) = σ (blockIndex B a)) :
    {w : WholeCell B (shape s) // weylDoubleCoset B (shape s) w.val =
      DoubleCoset.mk (blockWeyl (shape s)) (blockWeyl B) (Fin.revPerm * w.val.val * u⁻¹)} ≃
      P.AtCut s := by
  have he : (shape s).cuts = s := BlockShape.cuts_cutEquiv_symm s
  have h : (shape s).reverse = shape s := RowOrbits.symmetric (by rw [he]; exact hs)
  have hd := RowOrbits.standard_fits h
  rw [he] at hd
  exact L.fixedAtCut (RowOrbits.standard h) hs hd u Fin.revPerm hu (RowOrbits.block_rev h)

end ColumnOrbits
end Langlands.Endoscopy.TwistedAubert
