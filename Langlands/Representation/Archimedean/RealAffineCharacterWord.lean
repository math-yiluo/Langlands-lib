import Langlands.Representation.Archimedean.RealAffineCharacterCrossing
import Langlands.Representation.Archimedean.RealBlockFrobeniusWord

/-! # Affine words of real character crossings -/

noncomputable section

open Filter Langlands.LocalFactor.Archimedean
open scoped TensorProduct Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean.RealAffineCharacterCrossing

open InductionStages RealBlockFrobeniusMap RealCharacterPairReducible
open RealExponentDeformation

variable {n r : ℕ}

/-- The affine Lie action on a fixed compact model. -/
abbrev affineLie {ds es : List RealBlock} {v : Fin n → ℂ}
    (h : IsExponentShift n ds es v 1) (z : ℂ) (X : Matrix (Fin n) (Fin n) ℝ) :
    Module.End ℂ (KF n ds) :=
  realStandardLie n ds (1 ⊗ₜ X) + z • lieIncrement h X

variable {pre post p q : List (RealBlock × ℂ)} {a b : RealCharacterData} {s t : ℂ}

theorem markedPair_map (pre post : List (RealBlock × ℂ)) (a b : RealCharacterData) (s t : ℂ) :
    (markedPair pre post a b s t).map Prod.fst = blocks pre post a b := by
  simp only [markedPair, blocks, List.map_append, List.map_cons]

theorem markedPair_inStages (pre post p q : List (RealBlock × ℂ)) (a b : RealCharacterData)
    (s t : ℂ) :
    pre ++ markedPair p q a b s t ++ post = markedPair (pre ++ p) (q ++ post) a b s t := by
  simp only [markedPair, List.append_assoc, List.cons_append]

variable {xs ys : List (RealBlock × ℂ)}

/-- Add common surrounding blocks to the exponent shift of a marked list. -/
theorem stagedShift
    (hn : realRank (pre.map Prod.fst) + r + realRank (post.map Prod.fst) = n)
    (hx : realRank (xs.map Prod.fst) = r) (z : ℂ) :
    IsExponentShift n (pre.map Prod.fst ++ xs.map Prod.fst ++ post.map Prod.fst)
      (shiftedBlocks (pre ++ xs ++ post) z) (fun i => positionSlope (pre ++ xs ++ post) i) z := by
  simpa only [List.map_append] using isExponentShift_shiftedBlocks (pre ++ xs ++ post)
    (by simpa only [List.map_append, realRank_append', hx, Nat.add_assoc] using hn) z

private theorem eventually_data_lie
    {ds es ds₁ es₁ : List RealBlock} (hd : ds = blocks pre post a b)
    (he : es = blocks pre post b a)
    (hd₁ : ds₁ = shiftedBlocks (markedPair pre post a b s t) 1)
    (he₁ : es₁ = shiftedBlocks (markedPair pre post b a t s) 1)
    (hs : IsExponentShift n ds ds₁ (fun i => positionSlope (markedPair pre post a b s t) i) 1)
    (ht : IsExponentShift n es es₁ (fun i => positionSlope (markedPair pre post b a t s) i) 1)
    (D : ∀ z, IsBlockFrobData n ds es (realRank (pre.map Prod.fst))
      (RealCharacterPair.pairParity a b) (sigma0 a b) (crossingSymbol a b s t z))
    (hst : s ≠ t) :
    ∀ᶠ z in 𝓝 (0 : ℂ), ∀ X f,
      blockFrobMap (D z) (affineLie hs z X f) =
        affineLie ht z X (blockFrobMap (D z) f) := by
  subst ds
  subst es
  subst ds₁
  subst es₁
  exact realAffineCharacterCrossing hs.rank hst

private theorem eventually_data_comp
    {ds es : List RealBlock} (hd : ds = blocks pre post a b) (he : es = blocks pre post b a)
    (hn : realRank ds = n)
    (D : ∀ z, IsBlockFrobData n ds es (realRank (pre.map Prod.fst))
      (RealCharacterPair.pairParity a b) (sigma0 a b) (crossingSymbol a b s t z))
    (E : ∀ z, IsBlockFrobData n es ds (realRank (pre.map Prod.fst))
      (RealCharacterPair.pairParity b a) (sigma0 b a) (crossingSymbol b a t s z))
    (hst : s ≠ t) :
    ∀ᶠ z in 𝓝 (0 : ℂ), ∀ f : KF n ds,
      blockFrobMap (E z) (blockFrobMap (D z) f) = z ^ crossingOrder a b • f := by
  subst ds
  subst es
  filter_upwards [eventually_crossing_comp_opposite hn hst] with z hz f
  exact LinearMap.congr_fun hz f

variable (pre post)

private theorem crossingData_marked
    (hd : realRank ((markedPair p q a b s t).map Prod.fst) = r) (z : ℂ) :
    IsBlockFrobData r ((markedPair p q a b s t).map Prod.fst)
      ((markedPair p q b a t s).map Prod.fst) (realRank (p.map Prod.fst))
      (RealCharacterPair.pairParity a b) (sigma0 a b) (crossingSymbol a b s t z) := by
  simp only [markedPair_map] at hd ⊢
  exact crossingData hd s t z

private theorem rank_marked_swap (hd : realRank ((markedPair p q a b s t).map Prod.fst) = r) :
    realRank ((markedPair p q b a t s).map Prod.fst) = r := by
  simp only [markedPair_map] at hd ⊢
  exact rank_swap hd

/-- The Frobenius data of an oriented crossing with common surrounding blocks. -/
theorem crossingData_staged
    (hn : realRank (pre.map Prod.fst) + r + realRank (post.map Prod.fst) = n)
    (hd : realRank ((markedPair p q a b s t).map Prod.fst) = r) (z : ℂ) :
    IsBlockFrobData n
      (pre.map Prod.fst ++ (markedPair p q a b s t).map Prod.fst ++ post.map Prod.fst)
      (pre.map Prod.fst ++ (markedPair p q b a t s).map Prod.fst ++ post.map Prod.fst)
      (realRank (pre.map Prod.fst) + realRank (p.map Prod.fst))
      (RealCharacterPair.pairParity a b) (sigma0 a b) (crossingSymbol a b s t z) :=
  (crossingData_marked hd z).inStages hd (stagedShift (pre := pre) (post := post) hn
    (rank_marked_swap hd) 1).rank

private theorem staged_rank_prefix (pre p : List (RealBlock × ℂ)) :
    realRank (pre.map Prod.fst) + realRank (p.map Prod.fst) =
      realRank ((pre ++ p).map Prod.fst) := by
  simp only [List.map_append, realRank_append']

private theorem staged_blocks
    (pre post p q : List (RealBlock × ℂ)) (a b : RealCharacterData) (s t : ℂ) :
    pre.map Prod.fst ++ (markedPair p q a b s t).map Prod.fst ++ post.map Prod.fst =
      blocks (pre ++ p) (q ++ post) a b := by
  rw [← List.map_append, ← List.map_append, markedPair_inStages, markedPair_map]

private theorem eventually_staged_lie
    (hn : realRank (pre.map Prod.fst) + r + realRank (post.map Prod.fst) = n)
    (hd : realRank ((markedPair p q a b s t).map Prod.fst) = r) (hst : s ≠ t) :
    ∀ᶠ z in 𝓝 (0 : ℂ), ∀ X f,
      blockFrobMap (crossingData_staged pre post hn hd z)
        (affineLie (stagedShift hn hd 1) z X f) =
      affineLie (stagedShift hn (rank_marked_swap hd) 1) z X
        (blockFrobMap (crossingData_staged pre post hn hd z) f) := by
  have H := eventually_data_lie (staged_blocks pre post p q a b s t)
    (staged_blocks pre post p q b a t s)
    (congrArg (fun xs => shiftedBlocks xs 1) (markedPair_inStages pre post p q a b s t))
    (congrArg (fun xs => shiftedBlocks xs 1) (markedPair_inStages pre post p q b a t s))
    (by rw [← markedPair_inStages]; exact stagedShift hn hd 1)
    (by rw [← markedPair_inStages]; exact stagedShift hn (rank_marked_swap hd) 1)
    (fun z => by rw [← staged_rank_prefix]; exact crossingData_staged pre post hn hd z) hst
  simpa only [← markedPair_inStages, ← staged_rank_prefix] using H

private theorem eventually_staged_comp
    (hn : realRank (pre.map Prod.fst) + r + realRank (post.map Prod.fst) = n)
    (hd : realRank ((markedPair p q a b s t).map Prod.fst) = r) (hst : s ≠ t) :
    ∀ᶠ z in 𝓝 (0 : ℂ), ∀ f,
      blockFrobMap (crossingData_staged pre post hn (rank_marked_swap hd) z)
        (blockFrobMap (crossingData_staged pre post hn hd z) f) = z ^ crossingOrder a b • f := by
  have H := eventually_data_comp (staged_blocks pre post p q a b s t)
    (staged_blocks pre post p q b a t s) (stagedShift hn hd 1).rank
    (fun z => by rw [← staged_rank_prefix]; exact crossingData_staged pre post hn hd z)
    (fun z => by rw [← staged_rank_prefix]; exact crossingData_staged pre post hn (rank_marked_swap hd) z)
    hst
  simpa only [← staged_rank_prefix] using H

/-- A finite word of adjacent character swaps, each between distinct slopes. -/
inductive CharacterWord (r : ℕ) : List (RealBlock × ℂ) → List (RealBlock × ℂ) → Type
  | nil (xs : List (RealBlock × ℂ)) (hx : realRank (xs.map Prod.fst) = r) :
      CharacterWord r xs xs
  | cons {p q : List (RealBlock × ℂ)} {a b : RealCharacterData} {s t : ℂ}
      {ys : List (RealBlock × ℂ)} (hx : realRank ((markedPair p q a b s t).map Prod.fst) = r)
      (hst : s ≠ t) (w : CharacterWord r (markedPair p q b a t s) ys) :
      CharacterWord r (markedPair p q a b s t) ys

namespace CharacterWord

theorem source_rank : CharacterWord r xs ys → realRank (xs.map Prod.fst) = r
  | .nil _ hx => hx
  | .cons hx _ _ => hx

theorem target_rank : {xs ys : List (RealBlock × ℂ)} →
    CharacterWord r xs ys → realRank (ys.map Prod.fst) = r
  | _, _, .nil _ hx => hx
  | _, _, .cons _ _ w => w.target_rank

/-- Evaluate each oriented scalar symbol at the given parameter. -/
def toFrobeniusWord (z : ℂ) : {xs ys : List (RealBlock × ℂ)} →
    CharacterWord r xs ys → FrobeniusWord r (xs.map Prod.fst) (ys.map Prod.fst)
  | _, _, .nil _ _ => .nil _
  | _, _, .cons hx _ w => .cons (crossingData_marked hx z) (w.toFrobeniusWord z)

/-- The composite of the scalar crossings in the prescribed order, with common
surrounding blocks kept fixed. -/
def stagedMap (w : CharacterWord r xs ys)
    (hn : realRank (pre.map Prod.fst) + r + realRank (post.map Prod.fst) = n) (z : ℂ) :
    KF n (pre.map Prod.fst ++ xs.map Prod.fst ++ post.map Prod.fst) →ₗ[ℂ]
      KF n (pre.map Prod.fst ++ ys.map Prod.fst ++ post.map Prod.fst) :=
  ((w.toFrobeniusWord z).inStages (pre.map Prod.fst) (post.map Prod.fst) hn
    w.source_rank).toLinearMap

theorem eventually_map_affineLie (w : CharacterWord r xs ys)
    (hn : realRank (pre.map Prod.fst) + r + realRank (post.map Prod.fst) = n) :
    ∀ᶠ z in 𝓝 (0 : ℂ), ∀ X f,
      w.stagedMap pre post hn z (affineLie (stagedShift hn w.source_rank 1) z X f) =
        affineLie (stagedShift hn w.target_rank 1) z X (w.stagedMap pre post hn z f) := by
  induction w with
  | nil => exact Filter.Eventually.of_forall fun _ _ _ => rfl
  | cons hx hst w ih =>
    filter_upwards [eventually_staged_lie pre post hn hx hst, ih] with z h₁ h₂ X f
    change w.stagedMap pre post hn z
        (blockFrobMap (crossingData_staged pre post hn hx z)
          (affineLie (stagedShift hn hx 1) z X f)) = _
    rw [h₁ X f]
    exact h₂ X _

theorem stagedMap_kRep (w : CharacterWord r xs ys)
    (hn : realRank (pre.map Prod.fst) + r + realRank (post.map Prod.fst) = n)
    (z : ℂ) (k : unitaryCompact ℝ n)
    (f : KF n (pre.map Prod.fst ++ xs.map Prod.fst ++ post.map Prod.fst)) :
    w.stagedMap pre post hn z (kRep n _ k f) = kRep n _ k (w.stagedMap pre post hn z f) :=
  ((w.toFrobeniusWord z).inStages _ _ hn w.source_rank).map_kRep k f

/-- Perform one word followed by another. -/
def append : {xs ys zs : List (RealBlock × ℂ)} →
    CharacterWord r xs ys → CharacterWord r ys zs → CharacterWord r xs zs
  | _, _, _, .nil _ _, v => v
  | _, _, _, .cons hx hst w, v => .cons hx hst (w.append v)

theorem append_nil (w : CharacterWord r xs ys) :
    w.append (.nil ys w.target_rank) = w := by
  induction w with
  | nil => rfl
  | cons hx hst w ih => simp only [append, ih]

theorem append_assoc {zs ts : List (RealBlock × ℂ)} (w : CharacterWord r xs ys)
    (v : CharacterWord r ys zs) (u : CharacterWord r zs ts) :
    (w.append v).append u = w.append (v.append u) := by
  induction w with
  | nil => rfl
  | cons hx hst w ih => simp only [append, ih]

theorem stagedMap_append {zs : List (RealBlock × ℂ)} (w : CharacterWord r xs ys)
    (v : CharacterWord r ys zs)
    (hn : realRank (pre.map Prod.fst) + r + realRank (post.map Prod.fst) = n) (z : ℂ) :
    (w.append v).stagedMap pre post hn z =
      (v.stagedMap pre post hn z).comp (w.stagedMap pre post hn z) := by
  induction w with
  | nil => rfl
  | cons hx _ w ih =>
    ext f : 1
    change (w.append v).stagedMap pre post hn z
        (blockFrobMap (crossingData_staged pre post hn hx z) f) =
      v.stagedMap pre post hn z
        (w.stagedMap pre post hn z (blockFrobMap (crossingData_staged pre post hn hx z) f))
    rw [ih]
    rfl

/-- Reverse the order and the orientation of the crossings. -/
def reverse : {xs ys : List (RealBlock × ℂ)} → CharacterWord r xs ys → CharacterWord r ys xs
  | _, _, .nil xs hx => .nil xs hx
  | _, _, .cons hx hst w => w.reverse.append (.cons (rank_marked_swap hx) hst.symm (.nil _ hx))

theorem reverse_append {zs : List (RealBlock × ℂ)} (w : CharacterWord r xs ys)
    (v : CharacterWord r ys zs) : (w.append v).reverse = v.reverse.append w.reverse := by
  induction w with
  | nil => exact (append_nil v.reverse).symm
  | cons hx hst w ih => simp only [append, reverse, ih, append_assoc]

theorem reverse_reverse (w : CharacterWord r xs ys) : w.reverse.reverse = w := by
  induction w with
  | nil => rfl
  | cons hx hst w ih => simp only [reverse, reverse_append, append, ih]

/-- The sum of the scalar orders of the individual reciprocal composites. -/
def order : {xs ys : List (RealBlock × ℂ)} → CharacterWord r xs ys → ℕ
  | _, _, .nil _ _ => 0
  | _, _, .cons (a := a) (b := b) _ _ w => crossingOrder a b + w.order

theorem order_append {zs : List (RealBlock × ℂ)} (w : CharacterWord r xs ys)
    (v : CharacterWord r ys zs) : (w.append v).order = w.order + v.order := by
  induction w with
  | nil => simp only [append, order, Nat.zero_add]
  | cons hx hst w ih => simp only [append, order, ih, Nat.add_assoc]

theorem order_reverse (w : CharacterWord r xs ys) : w.reverse.order = w.order := by
  induction w with
  | nil => rfl
  | @cons _ _ a b _ _ _ _ _ w ih =>
    simp only [reverse, order_append, order, ih, Nat.add_zero, crossingOrder_comm b a]
    exact Nat.add_comm _ _

theorem eventually_reverse_stagedMap (w : CharacterWord r xs ys)
    (hn : realRank (pre.map Prod.fst) + r + realRank (post.map Prod.fst) = n) :
    ∀ᶠ z in 𝓝 (0 : ℂ), (w.reverse.stagedMap pre post hn z).comp (w.stagedMap pre post hn z) =
      (z ^ w.order) • LinearMap.id := by
  induction w with
  | nil => exact Filter.Eventually.of_forall fun z => by simp [order, reverse, stagedMap,
      toFrobeniusWord, FrobeniusWord.inStages, FrobeniusWord.toLinearMap]
  | @cons p q a b s t ys hx hst w ih =>
    filter_upwards [eventually_staged_comp pre post hn hx hst, ih] with z h₁ h₂
    rw [reverse, stagedMap_append]
    ext f : 1
    let T := blockFrobMap (crossingData_staged pre post hn hx z)
    let S := blockFrobMap (crossingData_staged pre post hn (rank_marked_swap hx) z)
    change S (((w.reverse.stagedMap pre post hn z).comp (w.stagedMap pre post hn z)) (T f)) =
      (z ^ (crossingOrder a b + w.order)) • f
    rw [h₂]
    change S ((z ^ w.order) • T f) = _
    rw [map_smul, show S (T f) = z ^ crossingOrder a b • f from h₁ f]
    rw [smul_smul, pow_add, mul_comm (z ^ w.order)]

theorem eventually_stagedMap_reverse (w : CharacterWord r xs ys)
    (hn : realRank (pre.map Prod.fst) + r + realRank (post.map Prod.fst) = n) :
    ∀ᶠ z in 𝓝 (0 : ℂ), (w.stagedMap pre post hn z).comp (w.reverse.stagedMap pre post hn z) =
      (z ^ w.order) • LinearMap.id := by
  simpa only [reverse_reverse, order_reverse] using w.reverse.eventually_reverse_stagedMap pre post hn

variable (n r xs ys)

/-- A finite word intertwines the affine Lie actions and its opposite word
gives a scalar multiple of the identity, uniformly on all compact-finite inputs. -/
def RealAffineCharacterWordStatement : Prop :=
  ∀ (w : CharacterWord r xs ys)
    (hn : realRank (pre.map Prod.fst) + r + realRank (post.map Prod.fst) = n),
    ∀ᶠ z in 𝓝 (0 : ℂ),
      (∀ X f, w.stagedMap pre post hn z (affineLie (stagedShift hn w.source_rank 1) z X f) =
        affineLie (stagedShift hn w.target_rank 1) z X (w.stagedMap pre post hn z f)) ∧
      (w.reverse.stagedMap pre post hn z).comp (w.stagedMap pre post hn z) =
        (z ^ w.order) • LinearMap.id ∧
      (w.stagedMap pre post hn z).comp (w.reverse.stagedMap pre post hn z) =
        (z ^ w.order) • LinearMap.id

theorem realAffineCharacterWord :
    RealAffineCharacterWordStatement (n := n) (r := r) (pre := pre) (post := post)
      (xs := xs) (ys := ys) := by
  intro w hn
  exact (w.eventually_map_affineLie pre post hn).and
    ((w.eventually_reverse_stagedMap pre post hn).and (w.eventually_stagedMap_reverse pre post hn))

end CharacterWord
end Langlands.Archimedean.RealAffineCharacterCrossing
