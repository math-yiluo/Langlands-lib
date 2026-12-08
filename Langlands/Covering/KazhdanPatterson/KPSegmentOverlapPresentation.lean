import Langlands.Covering.KazhdanPatterson.KPSegmentIntervalUnions
import Langlands.Covering.KazhdanPatterson.KPSegmentBaseAvoidance

/-! # A common interval presentation of overlapping segments -/

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

set_option hygiene false in
local notation "Seg" => KPCuspidalSegment.{u, u} hn hA K H c D ε

namespace KPCuspidalSegment

/-- A common presentation of two overlapping segments in precedence order. Measured from the
start of `whole`, the segment `B` starts at `offset` and `A` ends just before `cut`. -/
structure OverlapPresentation (A B : Seg) where
  whole : Seg
  offset : ℕ
  cut : ℕ
  offset_pos : 0 < offset
  offset_lt_cut : offset < cut
  cut_lt_length : cut < whole.val.length
  left_support : (whole.initial cut (offset_pos.trans offset_lt_cut)).val.support = A.val.support
  right_support : (whole.terminal offset (offset_lt_cut.trans cut_lt_length)).val.support =
    B.val.support

namespace OverlapPresentation

variable {A B : Seg} (P : OverlapPresentation A B)

/-- The presented first segment. -/
abbrev left : Seg := P.whole.initial P.cut (P.offset_pos.trans P.offset_lt_cut)

/-- The presented second segment. -/
abbrev right : Seg := P.whole.terminal P.offset (P.offset_lt_cut.trans P.cut_lt_length)

omit [NeZero n] in
/-- The length of the intersection is a proper splitting point of the second segment. -/
theorem right_cut_lt_length : P.cut - P.offset < P.right.val.length := by
  have hcut := P.cut_lt_length
  have hoffset := P.offset_lt_cut
  change P.cut - P.offset < P.whole.val.length - P.offset
  omega

/-- The intersection is the initial piece of the presented second segment. -/
abbrev overlap : Seg := P.right.initial (P.cut - P.offset) (Nat.sub_pos_of_lt P.offset_lt_cut)

/-- The part of the second segment strictly to the right of the first segment. -/
abbrev tail : Seg := P.whole.terminal P.cut P.cut_lt_length

set_option maxHeartbeats 600000 in
/-- The right-hand piece is the same for the splits of the second segment and the union. -/
theorem right_terminal_support :
    (P.right.terminal (P.cut - P.offset) P.right_cut_lt_length).val.support = P.tail.val.support := by
  have hcut := P.cut_lt_length
  have hoffset := P.offset_lt_cut
  have hs : P.whole.val.start + (P.offset : ℤ) + ((P.cut - P.offset : ℕ) : ℤ) =
      P.whole.val.start + (P.cut : ℤ) := by omega
  have hl : P.whole.val.length - P.offset - (P.cut - P.offset) = P.whole.val.length - P.cut := by
    omega
  let a := P.whole.val.start + (P.offset : ℤ) + ((P.cut - P.offset : ℕ) : ℤ)
  let l := P.whole.val.length - P.offset - (P.cut - P.offset)
  let b := P.whole.val.start + (P.cut : ℤ)
  let k := P.whole.val.length - P.cut
  calc
    (P.right.terminal (P.cut - P.offset) P.right_cut_lt_length).val.support =
        P.whole.lineClass '' Set.Ico a (a + (l : ℤ)) :=
      P.whole.interval_support_eq_image_Ico a l (Nat.sub_pos_of_lt P.right_cut_lt_length)
    _ = P.whole.lineClass '' Set.Ico b (b + (k : ℤ)) :=
      congrArg₂ (fun (x : ℤ) (m : ℕ) => P.whole.lineClass '' Set.Ico x (x + (m : ℤ))) hs hl
    _ = P.tail.val.support :=
      (P.whole.interval_support_eq_image_Ico b k (Nat.sub_pos_of_lt P.cut_lt_length)).symm

set_option maxHeartbeats 600000 in
/-- The whole interval has the union support. -/
theorem union_support : P.whole.val.support = A.val.support ∪ B.val.support := by
  have hp := P.offset_lt_cut
  have hq := P.cut_lt_length
  let a := P.whole.val.start
  let b := a + (P.offset : ℤ)
  let l := P.whole.val.length - P.offset
  have hl : 0 < l := Nat.sub_pos_of_lt (hp.trans hq)
  have he : b + (l : ℤ) = a + (P.whole.val.length : ℤ) := by dsimp only [b, l]; omega
  have hlen : (b + (l : ℤ) - a).toNat = P.whole.val.length := by omega
  have hU := P.whole.interval_support_union (P.offset_pos.trans hp) hl
    (show a ≤ b by dsimp only [b]; omega)
    (show a + (P.cut : ℤ) ≤ b + (l : ℤ) by omega)
    (show b ≤ a + (P.cut : ℤ) by dsimp only [b]; omega)
  have hwhole : P.whole.val.support =
      (P.whole.interval a (b + (l : ℤ) - a).toNat (by omega)).val.support := by
    exact (P.whole.interval_support_eq_image_Ico a _ P.whole.val.length_pos).trans
      ((congrArg (fun m : ℕ => P.whole.lineClass '' Set.Ico a (a + (m : ℤ))) hlen.symm).trans
        (P.whole.interval_support_eq_image_Ico a _ (by omega)).symm)
  exact hwhole.trans (hU.trans (congrArg₂ Set.union P.left_support P.right_support))

set_option maxHeartbeats 600000 in
/-- The initial piece of the second segment has the intersection support. -/
theorem intersection_support : P.overlap.val.support = A.val.support ∩ B.val.support := by
  have hp := P.offset_lt_cut
  have hq := P.cut_lt_length
  let a := P.whole.val.start
  let b := a + (P.offset : ℤ)
  let l := P.whole.val.length - P.offset
  have he : b + (l : ℤ) = a + (P.whole.val.length : ℤ) := by dsimp only [b, l]; omega
  have ho : b + ((P.cut - P.offset : ℕ) : ℤ) = a + (P.cut : ℤ) := by dsimp only [b]; omega
  have hJ := P.whole.interval_support_inter (P.offset_pos.trans hp)
    (Nat.sub_pos_of_lt (hp.trans hq))
    (show a ≤ b by dsimp only [b]; omega)
    (show a + (P.cut : ℤ) ≤ b + (l : ℤ) by omega)
  calc
    P.overlap.val.support = P.whole.lineClass '' Set.Ico b (b + ((P.cut - P.offset : ℕ) : ℤ)) :=
      P.whole.interval_support_eq_image_Ico b _ (Nat.sub_pos_of_lt hp)
    _ = P.whole.lineClass '' Set.Ico b (a + (P.cut : ℤ)) :=
      congrArg (fun x => P.whole.lineClass '' Set.Ico b x) ho
    _ = P.left.val.support ∩ P.right.val.support := hJ.symm
    _ = A.val.support ∩ B.val.support := congrArg₂ Set.inter P.left_support P.right_support

end OverlapPresentation

set_option maxHeartbeats 600000 in
/-- Two segments in precedence order with a nonempty intersection have an overlap presentation. -/
theorem Precedes.nonempty_overlapPresentation {A B : Seg} (h : A.Precedes B)
    (hinter : A.val.support ∩ B.val.support ≠ ∅) : Nonempty (OverlapPresentation A B) := by
  obtain ⟨-, E, b, l, hl, hE, hB, hab, hend, hgap⟩ := h
  let a := E.val.start
  let q := E.val.length
  have htouch : b < a + (q : ℤ) := by
    by_contra! hle
    have hi := E.interval_support_inter E.val.length_pos hl hab.le hend.le
    have hI : Set.Ico b (a + (q : ℤ)) = ∅ := Set.Ico_eq_empty (not_lt.mpr hle)
    have he : E.lineClass '' Set.Ico b (a + (q : ℤ)) = ∅ := by
      rw [hI, Set.image_empty]
    exact hinter ((congrArg₂ Set.inter hE.symm hB.symm).trans (hi.trans he))
  let p := (b - a).toNat
  let m := (b + (l : ℤ) - a).toNat
  have hp : 0 < p := by dsimp only [p]; omega
  have hpq : p < q := by dsimp only [p]; omega
  have hqm : q < m := by dsimp only [m]; omega
  let U := E.interval a m (by omega)
  have hstart : a + (p : ℤ) = b := by dsimp only [p]; omega
  have hlength : m - p = l := by dsimp only [m, p]; omega
  refine ⟨⟨U, p, q, hp, hpq, hqm, hE, ?_⟩⟩
  calc
    (U.terminal p (hpq.trans hqm)).val.support =
        E.lineClass '' Set.Ico (a + (p : ℤ)) (a + (p : ℤ) + ((m - p : ℕ) : ℤ)) :=
      E.interval_support_eq_image_Ico (a + (p : ℤ)) (m - p) (Nat.sub_pos_of_lt (hpq.trans hqm))
    _ = E.lineClass '' Set.Ico b (b + (l : ℤ)) :=
      congrArg₂ (fun (x : ℤ) (k : ℕ) => E.lineClass '' Set.Ico x (x + (k : ℤ))) hstart hlength
    _ = B.val.support := (E.interval_support_eq_image_Ico b l hl).symm.trans hB

end KPCuspidalSegment
end Langlands.KazhdanPatterson
