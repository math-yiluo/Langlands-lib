import Langlands.Covering.KazhdanPatterson.KPSegmentGroupJacquetTail
import Langlands.Covering.KazhdanPatterson.KPSegmentWeakLinkOrientation
import Langlands.Covering.KazhdanPatterson.KPMultisegmentEndpointOrder
import Langlands.Covering.KazhdanPatterson.KPMultisegmentRegrouping

/-! # Grouping the segments of a multisegment by the class of their last members

Mínguez and Sécherre, *Représentations banales de GL_m(D)*, §5.3, (5.3), group the segments of a
multisegment by their final extremity and order the groups so that the product of the group
products is a standard product. This module gives the weak-class form of that grouping for the
Kazhdan–Patterson covers: every ordering `d` has a reordering `flatten C e` that satisfies the
condition of Kaplan, Lapid and Zou, Theorem 7.5, and is the concatenation of orderings `e i` of
groups of segments, where all segments of `e i` end with a member of one weak class `x i`
(`KPMultisegmentOrdering.HasCommonLastClass`) and `x i` is the class of no member of a segment of
a later group (`KPMultisegmentOrdering.exists_lastClassGrouping`). It also shows that segments
with the same last weak class are not weakly linked.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe u

/-- Counting occurrences in the concatenation of the label classes of a list. -/
private theorem perm_flatten_map_filter {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (l : List α) {L : List β} (hL : L.Nodup) (hcov : ∀ a ∈ l, f a ∈ L) :
    (L.map fun x => l.filter fun a => f a = x).flatten.Perm l := by
  rw [List.perm_iff_count]
  intro a
  have key : ∀ L : List β, L.Nodup →
      (L.map fun x => (l.filter fun b => f b = x).count a).sum =
        if f a ∈ L then l.count a else 0 := by
    intro L hL
    induction L with
    | nil => simp
    | cons x L ih =>
      rw [List.nodup_cons] at hL
      rw [List.map_cons, List.sum_cons, ih hL.2]
      by_cases hx : f a = x
      · subst hx
        rw [List.count_filter (by simp)]
        simp [hL.1]
      · have h0 : (l.filter fun b => f b = x).count a = 0 :=
          List.count_eq_zero.mpr fun h => hx (by simpa using (List.mem_filter.mp h).2)
        rw [h0, Nat.zero_add]
        simp [hx]
  rw [List.count_flatten, List.map_map]
  change (L.map fun x => (l.filter fun b => f b = x).count a).sum = l.count a
  rw [key L hL]
  split_ifs with h
  · rfl
  · exact (List.count_eq_zero.mpr fun ha => h (hcov a ha)).symm

/-- A list splits, up to permutation, into nonempty groups on which a label is constant, with
different labels on different groups, listed in increasing order of a key that depends only on
the label. -/
theorem List.exists_labelGroups {α β : Type*} (f : α → β) (key : α → ℝ)
    (hkey : ∀ a b, f a = f b → key a = key b) (l : List α) :
    ∃ gs : List (List α), (∀ g ∈ gs, g ≠ []) ∧ gs.flatten.Perm l ∧
      (∀ g ∈ gs, ∀ a ∈ g, ∀ b ∈ g, f a = f b) ∧
      gs.Pairwise (fun g g' => ∀ a ∈ g, ∀ b ∈ g', f a ≠ f b ∧ key a ≤ key b) := by
  classical
  let L := (l.map f).dedup
  let kb : β → ℝ := fun x => if h : ∃ a ∈ l, f a = x then key h.choose else 0
  have hkb : ∀ a ∈ l, kb (f a) = key a := by
    intro a ha
    have h : ∃ b ∈ l, f b = f a := ⟨a, ha, rfl⟩
    change (if h : ∃ b ∈ l, f b = f a then key h.choose else 0) = key a
    split
    · next h' => exact hkey _ _ h'.choose_spec.2
    · next h' => exact absurd h h'
  let R : β → β → Prop := fun x y => kb x ≤ kb y
  let : Std.Total R := ⟨fun _ _ => le_total _ _⟩
  let : IsTrans β R := ⟨fun _ _ _ => le_trans⟩
  let L' := L.mergeSort (R · ·)
  have hperm : L'.Perm L := List.mergeSort_perm _ _
  have hsorted : L'.Pairwise R := List.pairwise_mergeSort' R L
  have hnodup : L'.Nodup := hperm.nodup_iff.mpr (List.nodup_dedup _)
  refine ⟨L'.map fun x => l.filter fun a => f a = x, ?_, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp (hperm.subset hx))
    exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨ha, by simp⟩)
  · exact perm_flatten_map_filter f l hnodup fun a ha =>
      hperm.symm.subset (List.mem_dedup.mpr (List.mem_map_of_mem ha))
  · intro g hg a ha b hb
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hg
    have ha' := (List.mem_filter.mp ha).2
    have hb' := (List.mem_filter.mp hb).2
    simp only [decide_eq_true_eq] at ha' hb'
    rw [ha', hb']
  · rw [List.pairwise_map]
    refine (hsorted.and hnodup).imp ?_
    rintro x y ⟨hxy, hne⟩ a ha b hb
    obtain ⟨ha, hfa⟩ := List.mem_filter.mp ha
    obtain ⟨hb, hfb⟩ := List.mem_filter.mp hb
    simp only [decide_eq_true_eq] at hfa hfb
    refine ⟨by rw [hfa, hfb]; exact hne, ?_⟩
    rw [← hkb a ha, ← hkb b hb, hfa, hfb]
    exact hxy

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData
    (projection ((K r).pointwiseMul (_root_.Langlands.KazhdanPatterson.determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

omit [NeZero n] in
/-- Segments whose members at two positions have the same weak class have the same cuspidal
rank. -/
theorem KPCuspidalSegment.rank_eq_of_memberWeakClass_eq
    {Δ Γ : KPCuspidalSegment.{u, u} hn hA K H c D ε} {i j : ℕ}
    (h : Δ.memberWeakClass i = Γ.memberWeakClass j) : Δ.val.rank = Γ.val.rank :=
  congrArg Sigma.fst h

/-- The weak class of the last member of a cuspidal segment `Δ`, the member at position
`Δ.val.length - 1`. -/
def KPCuspidalSegment.lastWeakClass (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) :
    KPWeakClass hn K H c D ε :=
  Δ.memberWeakClass (Δ.val.length - 1)

/-- Two cuspidal segments whose last members have the same weak class are not weakly linked. -/
theorem KPCuspidalSegment.not_isWeaklyLinked_of_lastWeakClass_eq
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε)
    {Δ Γ : KPCuspidalSegment.{u, u} hn hA K H c D ε}
    (h : Δ.lastWeakClass = Γ.lastWeakClass) :
    ¬ Δ.IsWeaklyLinked Γ := by
  intro hlink
  obtain ⟨a, ha⟩ := exists_scalar_abs_lt_one (F := F)
  have hExp := hUnique.exponent_eq_of_isBaseWeaklyEquivalent
  have hnorm : segmentLastMemberNorm a Δ = segmentLastMemberNorm a Γ :=
    KPCuspidalSegment.norm_memberScalarValue_eq_of_memberWeakClass_eq h a
  rcases hlink.weaklyPrecedes_or_weaklyPrecedes hUnique with hp | hp
  · exact (segmentLastMemberNorm_lt_of_weaklyPrecedes hExp a ha hp).ne hnorm.symm
  · exact (segmentLastMemberNorm_lt_of_weaklyPrecedes hExp a ha hp).ne hnorm

/-- If a member of a cuspidal segment `Γ` has the weak class of the last member of `Δ`, and the
scalar norm at the last member of `Δ` is at most that at the last member of `Γ`, then that member
is the last member of `Γ`: the scalar norms of the members of `Γ` decrease strictly. -/
theorem KPCuspidalSegment.lastWeakClass_eq_of_memberWeakClass_eq (a : Fˣ)
    (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1)
    {Δ Γ : KPCuspidalSegment.{u, u} hn hA K H c D ε} {t : ℕ} (htlt : t < Γ.val.length)
    (ht : Γ.memberWeakClass t = Δ.lastWeakClass)
    (hle : segmentLastMemberNorm a Δ ≤ segmentLastMemberNorm a Γ) :
    Γ.lastWeakClass = Δ.lastWeakClass := by
  have hnorm := KPCuspidalSegment.norm_memberScalarValue_eq_of_memberWeakClass_eq ht a
  have htlast : t = Γ.val.length - 1 := by
    by_contra hne'
    have hstrict := Γ.memberScalarNorm_strictAnti a ha
      (show t < Γ.val.length - 1 by omega)
    exact (not_lt_of_ge hle) (hstrict.trans_eq (hnorm.trans rfl))
  unfold KPCuspidalSegment.lastWeakClass
  rw [← htlast]
  exact ht

/-- **Grouping by last members.** Assume that base weakly equivalent cuspidal segments have the
same exponent (`hExp`). Every ordering `d` of rank `r` has a reordering `flatten C e`, an
ordering of the same multisegment in which no segment weakly precedes a later one, that is the
concatenation of orderings `e i` of groups of its segments along a block shape `C` of `r`, such
that all segments of `e i` end with a member of one weak class `x i`, and `x i` is the class of
no member of a segment of a later group `e j`, `i < j`. -/
theorem KPMultisegmentOrdering.exists_lastClassGrouping
    (hExp : ∀ (Δ Δ' : KPCuspidalSegment.{u, u} hn hA K H c D ε) (hr : Δ.val.rank = Δ'.val.rank),
      Δ.IsBaseWeaklyEquivalent Δ' hr → Δ.val.exponent = Δ'.val.exponent)
    {r : ℕ} (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) :
    ∃ (C : BlockShape r)
      (e : ∀ i : Fin C.length, KPMultisegmentOrdering.{u, u} hn hA K H c D ε (C.size i))
      (x : Fin C.length → KPWeakClass hn K H c D ε),
      (KPMultisegmentOrdering.flatten C e).multisegment = d.multisegment ∧
      (KPMultisegmentOrdering.flatten C e).IsPrecedenceOrdered ∧
      (∀ i, (e i).HasCommonLastClass (x i)) ∧
      ∀ i j, i < j → x i ∉ (e j).cuspidalWord := by
  obtain ⟨a, ha⟩ := exists_scalar_abs_lt_one (F := F)
  obtain ⟨gs, hne, hperm, hsame, hpair⟩ := List.exists_labelGroups
    (fun Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε => Δ.lastWeakClass)
    (segmentLastMemberNorm a)
    (fun Δ Γ h => KPCuspidalSegment.norm_memberScalarValue_eq_of_memberWeakClass_eq h a)
    (List.ofFn d.segments)
  have hcoe : ((gs.flatten : List (KPCuspidalSegment.{u, u} hn hA K H c D ε)) :
      KPMultisegment.{u, u} hn hA K H c D ε) = d.multisegment :=
    Multiset.coe_eq_coe.mpr hperm
  have hsum : (gs.map fun g : List (KPCuspidalSegment.{u, u} hn hA K H c D ε) =>
      KPMultisegment.degree (g : KPMultisegment.{u, u} hn hA K H c D ε)).sum = r := by
    rw [KPMultisegment.sum_degree_flatten, hcoe]
    exact d.multisegment_degree
  have hflat := ofFn_flatten_kpGroupOrdering gs hne hsum
  have hgne (i : Fin (kpGroupShape gs hne hsum).length) : gs.get i ≠ [] :=
    hne _ (List.get_mem _ _)
  have hmemk (i : Fin (kpGroupShape gs hne hsum).length)
      (k : Fin (kpGroupOrdering gs hne hsum i).length) :
      (kpGroupOrdering gs hne hsum i).segments k ∈ gs.get i := by
    have hofFn : List.ofFn (kpGroupOrdering gs hne hsum i).segments = gs.get i := by
      change List.ofFn (gs.get i).get = gs.get i
      exact List.ofFn_get _
    rw [← hofFn]
    exact List.mem_ofFn.mpr ⟨k, rfl⟩
  refine ⟨kpGroupShape gs hne hsum, kpGroupOrdering gs hne hsum,
    fun i => ((gs.get i).head (hgne i)).lastWeakClass, ?_, ?_, ?_, ?_⟩
  · change ((List.ofFn (KPMultisegmentOrdering.flatten _ _).segments :
      List (KPCuspidalSegment.{u, u} hn hA K H c D ε)) : KPMultisegment.{u, u} hn hA K H c D ε) = _
    rw [hflat]
    exact hcoe
  · rw [KPMultisegmentOrdering.isPrecedenceOrdered_iff_pairwise, hflat, List.pairwise_flatten]
    refine ⟨fun g hg => List.pairwise_of_forall_mem_list fun Δ hΔ Γ hΓ hprec => ?_,
      hpair.imp fun h Δ hΔ Γ hΓ hprec => ?_⟩
    · have hnorm : segmentLastMemberNorm a Δ = segmentLastMemberNorm a Γ :=
        KPCuspidalSegment.norm_memberScalarValue_eq_of_memberWeakClass_eq (hsame g hg Δ hΔ Γ hΓ) a
      exact (segmentLastMemberNorm_lt_of_weaklyPrecedes hExp a ha hprec).ne hnorm.symm
    · exact (not_lt_of_ge (h Δ hΔ Γ hΓ).2)
        (segmentLastMemberNorm_lt_of_weaklyPrecedes hExp a ha hprec)
  · intro i k
    exact hsame (gs.get i) (List.get_mem _ _) _ (hmemk i k) ((gs.get i).head (hgne i))
      (List.head_mem _)
  · intro i j hij hmem
    rw [KPMultisegmentOrdering.cuspidalWord_eq_flatten, List.mem_flatten] at hmem
    obtain ⟨w, hw, hxw⟩ := hmem
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hw
    obtain ⟨t, ht⟩ := List.mem_ofFn.mp hxw
    obtain ⟨hlab, hle⟩ := List.pairwise_iff_get.mp hpair i j hij _ (List.head_mem (hgne i)) _
      (hmemk j k)
    exact hlab (KPCuspidalSegment.lastWeakClass_eq_of_memberWeakClass_eq a ha t.isLt ht hle).symm

end Langlands.KazhdanPatterson
