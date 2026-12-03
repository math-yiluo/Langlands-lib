import Langlands.Combinatorics.RelationInversionExposure
import Langlands.Covering.KazhdanPatterson.KPMultisegment
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Perm.Basic

/-! # Lists and exchanges of allowed genuine multisegment enumerations -/

namespace Langlands.Combinatorics

universe u

variable {α : Type u} {R : α → α → Prop}

private theorem unrelatedReachable_cons (a : α) {l l' : List α}
    (h : UnrelatedSwapReachable R l l') : UnrelatedSwapReachable R (a :: l) (a :: l') := by
  induction h with
  | refl => exact UnrelatedSwapReachable.refl _
  | tail h hs ih =>
    obtain ⟨s, t, b, c, rfl, rfl, hb, hc⟩ := hs
    exact ih.trans (UnrelatedSwapReachable.swap (a :: s) t b c hb hc)

private theorem unrelatedReachable_move_to_front (a : α) (s t : List α)
    (h : ∀ b ∈ s, ¬ R b a ∧ ¬ R a b) : UnrelatedSwapReachable R (s ++ a :: t) (a :: (s ++ t)) := by
  induction s with
  | nil => exact UnrelatedSwapReachable.refl _
  | cons b s ih =>
    have hb := h b List.mem_cons_self
    have hs := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    exact (unrelatedReachable_cons b hs).trans (UnrelatedSwapReachable.swap [] (s ++ t) b a hb.1 hb.2)

/-- Two permutations with no forward relation pairs differ by adjacent exchanges of
pairs unrelated in either direction. Occurrences of equal entries are counted separately. -/
theorem UnrelatedSwapReachable.of_perm_pairwise {l l' : List α} (hp : l.Perm l')
    (hl : l.Pairwise (fun a b => ¬ R a b)) (hl' : l'.Pairwise (fun a b => ¬ R a b)) :
    UnrelatedSwapReachable R l l' := by
  induction l' generalizing l with
  | nil =>
    obtain rfl := List.perm_nil.mp hp
    exact UnrelatedSwapReachable.refl _
  | cons a t ih =>
    have ha : a ∈ l := hp.mem_iff.mpr List.mem_cons_self
    obtain ⟨p, q, rfl⟩ := List.mem_iff_append.mp ha
    have hperm : (p ++ q).Perm t :=
      (List.perm_middle.symm.trans hp).cons_inv
    have hleft := List.pairwise_append.mp hl
    have hright := List.pairwise_cons.mp hl'
    have hu (b) (hb : b ∈ p) : ¬ R b a ∧ ¬ R a b :=
      ⟨hleft.2.2 b hb a List.mem_cons_self,
        hright.1 b (hperm.mem_iff.mp (List.mem_append.mpr (Or.inl hb)))⟩
    have htail : (p ++ q).Pairwise (fun a b => ¬ R a b) :=
      List.pairwise_append.mpr ⟨hleft.1, (List.pairwise_cons.mp hleft.2.1).2,
        fun x hx y hy => hleft.2.2 x hx y (List.mem_cons_of_mem _ hy)⟩
    exact (unrelatedReachable_move_to_front a p q hu).trans
      (unrelatedReachable_cons a (ih hperm htail hright.2))

/-- Replacing individual entries by entries with the same labels and permuting the
result gives every enumeration of the same multiset of labels. -/
theorem exists_forall₂_label_eq_of_map_perm {β : Type*} (f : α → β) {l l' : List α}
    (h : (l.map f).Perm (l'.map f)) :
    ∃ t, List.Forall₂ (fun a b => f a = f b) l t ∧ t.Perm l' := by
  have hr : List.Forall₂ (fun b a => b = f a) (l'.map f) l' :=
    List.forall₂_map_left_iff.mpr (List.forall₂_same.mpr fun _ _ => rfl)
  obtain ⟨t, ht, hp⟩ := List.perm_comp_forall₂ h hr
  exact ⟨t, List.forall₂_map_left_iff.mp ht, hp⟩

end Langlands.Combinatorics

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

/-- Weak precedence is invariant under changing presentations of either support. -/
theorem KPCuspidalSegment.weaklyPrecedes_congr_support
    {a b a' b' : KPCuspidalSegment.{u, v} hn hA K H c D ε}
    (ha : a.val.support = a'.val.support) (hb : b.val.support = b'.val.support) :
    a.WeaklyPrecedes b ↔ a'.WeaklyPrecedes b' := by
  simp only [KPCuspidalSegment.WeaklyPrecedes, KPCuspidalSegment.IsWeaklyEquivalent,
    KPCuspidalSegment.Precedes, KPCuspidalSegment.IsLinked, ha, hb]

end Langlands.KazhdanPatterson

namespace Langlands.KazhdanPatterson.KPMultisegmentOrdering

open Langlands.Combinatorics
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

/-- Regard a list of genuine segments as a rank-indexed enumeration. -/
def ofList (l : List (KPCuspidalSegment.{u, v} hn hA K H c D ε)) :
    KPMultisegmentOrdering.{u, v} hn hA K H c D ε
      (KPMultisegment.degree (l : Multiset (KPCuspidalSegment.{u, v} hn hA K H c D ε))) where
  length := l.length
  segments := l.get
  degree_sum := by
    have h := congrArg List.sum (List.ofFn_getElem_eq_map l (fun Δ => Δ.val.degree))
    simpa only [KPMultisegment.degree, Multiset.map_coe, Multiset.sum_coe, List.sum_ofFn,
      List.get_eq_getElem] using h

@[simp]
theorem multisegment_ofList (l : List (KPCuspidalSegment.{u, v} hn hA K H c D ε)) :
    (ofList l).multisegment = (l : Multiset (KPCuspidalSegment.{u, v} hn hA K H c D ε)) := by
  change (List.ofFn l.get : Multiset (KPCuspidalSegment.{u, v} hn hA K H c D ε)) = _
  rw [List.ofFn_get]

variable {r : ℕ} (d : KPMultisegmentOrdering.{u, v} hn hA K H c D ε r)

/-- The nonprecedence condition on a rank-indexed enumeration is the pairwise list condition. -/
theorem isPrecedenceOrdered_iff_pairwise : d.IsPrecedenceOrdered ↔
    (List.ofFn d.segments).Pairwise (fun a b => ¬ a.WeaklyPrecedes b) := by
  unfold IsPrecedenceOrdered
  rw [List.pairwise_ofFn]

/-- Two allowed enumerations of the same presentations are connected by exchanges of
adjacent pairs with no weak precedence in either direction. -/
theorem reachable_of_ordered_of_multisegment_eq
    (d' : KPMultisegmentOrdering.{u, v} hn hA K H c D ε r)
    (h : d.multisegment = d'.multisegment) (hd : d.IsPrecedenceOrdered) (hd' : d'.IsPrecedenceOrdered) :
    UnrelatedSwapReachable KPCuspidalSegment.WeaklyPrecedes (List.ofFn d.segments)
      (List.ofFn d'.segments) :=
  UnrelatedSwapReachable.of_perm_pairwise (Multiset.coe_eq_coe.mp h)
    (d.isPrecedenceOrdered_iff_pairwise.mp hd) (d'.isPrecedenceOrdered_iff_pairwise.mp hd')

/-- To pass between allowed enumerations of the same underlying segments, one can
first change the presentation at each position and then use unrelated adjacent swaps. -/
theorem exists_support_replacement_of_sameSegments
    (d' : KPMultisegmentOrdering.{u, v} hn hA K H c D ε r)
    (h : d.multisegment.SameSegments d'.multisegment)
    (hd : d.IsPrecedenceOrdered) (hd' : d'.IsPrecedenceOrdered) :
    ∃ l : List (KPCuspidalSegment.{u, v} hn hA K H c D ε),
      List.Forall₂ (fun a b => a.val.support = b.val.support) (List.ofFn d.segments) l ∧
      UnrelatedSwapReachable KPCuspidalSegment.WeaklyPrecedes l (List.ofFn d'.segments) := by
  have hperm :
      ((List.ofFn d.segments).map (fun Δ => Δ.val.support)).Perm
        ((List.ofFn d'.segments).map (fun Δ => Δ.val.support)) := by
    apply Multiset.coe_eq_coe.mp
    simpa only [KPMultisegment.SameSegments, multisegment, Multiset.map_coe] using h
  obtain ⟨l, hl, hp⟩ := exists_forall₂_label_eq_of_map_perm
    (fun Δ : KPCuspidalSegment.{u, v} hn hA K H c D ε => Δ.val.support) hperm
  refine ⟨l, hl, UnrelatedSwapReachable.of_perm_pairwise hp ?_
    (d'.isPrecedenceOrdered_iff_pairwise.mp hd')⟩
  let l₀ := List.ofFn d.segments
  have hd₀ : l₀.Pairwise (fun a b => ¬ a.WeaklyPrecedes b) :=
    d.isPrecedenceOrdered_iff_pairwise.mp hd
  rw [← List.ofFn_get l₀, List.pairwise_ofFn] at hd₀
  rw [← List.ofFn_get l, List.pairwise_ofFn]
  intro i j hij hprec
  have hi := hl.get (i := i.val) (by rw [hl.length_eq]; exact i.isLt) i.isLt
  have hj := hl.get (i := j.val) (by rw [hl.length_eq]; exact j.isLt) j.isLt
  exact hd₀ (i := i.cast hl.length_eq.symm) (j := j.cast hl.length_eq.symm) hij
    ((KPCuspidalSegment.weaklyPrecedes_congr_support hi hj).mpr hprec)

end Langlands.KazhdanPatterson.KPMultisegmentOrdering
