import Langlands.Covering.KazhdanPatterson.KPSegmentGroupHeadJacquetTail
import Langlands.Covering.KazhdanPatterson.KPMultisegmentLastClassGrouping

/-! # Grouping the segments of a multisegment by the class of their first members

The counterpart, for products of segment heads, of the grouping by last members of
`KPMultisegmentLastClassGrouping`. Every ordering `d` has a reordering of the same multisegment
that satisfies the condition of Kaplan, Lapid and Zou, Theorem 7.5, and is the concatenation, in
the reverse order of a block shape `B`, of orderings `e i` of groups of segments, where all
segments of `e i` begin with a member of one weak class `y i`
(`KPMultisegmentOrdering.HasCommonFirstClass`) and `y i` is the class of no member of a segment
of a group `e j` with `i < j` (`KPMultisegmentOrdering.exists_firstClassGrouping`). It also shows
that segments with the same first weak class are not weakly linked.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe u

/-- Listing a function composed with `Fin.rev` reverses the list. -/
private theorem ofFn_comp_rev' {α : Type*} {m : ℕ} (f : Fin m → α) :
    List.ofFn (fun i => f i.rev) = (List.ofFn f).reverse := by
  simp only [List.ofFn_eq_map, ← List.map_reverse, List.finRange_reverse, List.map_map]
  rfl

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData
    (projection ((K r).pointwiseMul (_root_.Langlands.KazhdanPatterson.determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

/-- Two cuspidal segments whose first members have the same weak class are not weakly
linked. -/
theorem KPCuspidalSegment.not_isWeaklyLinked_of_firstWeakClass_eq
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε)
    {Δ Γ : KPCuspidalSegment.{u, u} hn hA K H c D ε}
    (h : Δ.memberWeakClass 0 = Γ.memberWeakClass 0) :
    ¬ Δ.IsWeaklyLinked Γ := by
  intro hlink
  obtain ⟨a, ha⟩ := exists_scalar_abs_lt_one (F := F)
  have hExp := hUnique.exponent_eq_of_isBaseWeaklyEquivalent
  have hnorm : segmentFirstMemberNorm a Δ = segmentFirstMemberNorm a Γ :=
    KPCuspidalSegment.norm_memberScalarValue_eq_of_memberWeakClass_eq h a
  rcases hlink.weaklyPrecedes_or_weaklyPrecedes hUnique with hp | hp
  · exact (segmentFirstMemberNorm_lt_of_weaklyPrecedes hExp a ha hp).ne hnorm.symm
  · exact (segmentFirstMemberNorm_lt_of_weaklyPrecedes hExp a ha hp).ne hnorm

/-- If a member of a cuspidal segment `Γ` has the weak class of the first member of `Δ`, and the
scalar norm at the first member of `Γ` is at most that at the first member of `Δ`, then that
member is the first member of `Γ`: the scalar norms of the members of `Γ` decrease strictly. -/
theorem KPCuspidalSegment.firstWeakClass_eq_of_memberWeakClass_eq (a : Fˣ)
    (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1)
    {Δ Γ : KPCuspidalSegment.{u, u} hn hA K H c D ε} {t : ℕ}
    (ht : Γ.memberWeakClass t = Δ.memberWeakClass 0)
    (hle : segmentFirstMemberNorm a Γ ≤ segmentFirstMemberNorm a Δ) :
    Γ.memberWeakClass 0 = Δ.memberWeakClass 0 := by
  have hnorm := KPCuspidalSegment.norm_memberScalarValue_eq_of_memberWeakClass_eq ht a
  have ht0 : t = 0 := by
    by_contra hne
    have hstrict := Γ.memberScalarNorm_strictAnti a ha (show 0 < t by omega)
    exact (not_lt_of_ge hle) (hnorm.symm.trans_lt hstrict)
  rw [ht0] at ht
  exact ht

/-- **Grouping by first members.** Assume that base weakly equivalent cuspidal segments have the
same exponent (`hExp`). For every ordering `d` of rank `r` there are a block shape `B` of `r`,
orderings `e i` of groups of segments of `d` along `B` and weak classes `y i` such that the
concatenation `flatten B.reverse (fun i => e i.rev)` of the groups in the reverse order of `B`
is an ordering of the same multisegment in which no segment weakly precedes a later one, all
segments of `e i` begin with a member of the weak class `y i`, and `y i` is the class of no
member of a segment of a group `e j` with `i < j`. -/
theorem KPMultisegmentOrdering.exists_firstClassGrouping
    (hExp : ∀ (Δ Δ' : KPCuspidalSegment.{u, u} hn hA K H c D ε) (hr : Δ.val.rank = Δ'.val.rank),
      Δ.IsBaseWeaklyEquivalent Δ' hr → Δ.val.exponent = Δ'.val.exponent)
    {r : ℕ} (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) :
    ∃ (B : BlockShape r)
      (e : ∀ i : Fin B.length, KPMultisegmentOrdering.{u, u} hn hA K H c D ε (B.size i))
      (y : Fin B.length → KPWeakClass hn K H c D ε),
      (KPMultisegmentOrdering.flatten B.reverse (fun i => e i.rev)).multisegment =
        d.multisegment ∧
      (KPMultisegmentOrdering.flatten B.reverse (fun i => e i.rev)).IsPrecedenceOrdered ∧
      (∀ i, (e i).HasCommonFirstClass (y i)) ∧
      ∀ i j, i < j → y i ∉ (e j).cuspidalWord := by
  obtain ⟨a, ha⟩ := exists_scalar_abs_lt_one (F := F)
  obtain ⟨gs, hne, hperm, hsame, hpair⟩ := List.exists_labelGroups
    (fun Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε => Δ.memberWeakClass 0)
    (fun Δ => -segmentFirstMemberNorm a Δ)
    (fun Δ Γ h => congrArg Neg.neg
      (KPCuspidalSegment.norm_memberScalarValue_eq_of_memberWeakClass_eq h a))
    (List.ofFn d.segments)
  have hcoe : ((gs.flatten : List (KPCuspidalSegment.{u, u} hn hA K H c D ε)) :
      KPMultisegment.{u, u} hn hA K H c D ε) = d.multisegment :=
    Multiset.coe_eq_coe.mpr hperm
  have hsum : (gs.map fun g : List (KPCuspidalSegment.{u, u} hn hA K H c D ε) =>
      KPMultisegment.degree (g : KPMultisegment.{u, u} hn hA K H c D ε)).sum = r := by
    rw [KPMultisegment.sum_degree_flatten, hcoe]
    exact d.multisegment_degree
  let B := kpGroupShape gs hne hsum
  let e := kpGroupOrdering gs hne hsum
  have hflat : List.ofFn (KPMultisegmentOrdering.flatten B.reverse (fun i => e i.rev)).segments =
      gs.reverse.flatten := by
    refine (KPMultisegmentOrdering.ofFn_flatten B.reverse (fun i => e i.rev)).trans ?_
    congr 1
    change (List.ofFn fun i : Fin gs.length => List.ofFn (gs.get i.rev).get) = gs.reverse
    rw [ofFn_comp_rev' (fun i : Fin gs.length => List.ofFn (gs.get i).get)]
    simp only [List.ofFn_get]
  have hgne (i : Fin B.length) : gs.get i ≠ [] := hne _ (List.get_mem _ _)
  have hmemk (i : Fin B.length) (k : Fin (e i).length) : (e i).segments k ∈ gs.get i := by
    have hofFn : List.ofFn (e i).segments = gs.get i := by
      change List.ofFn (gs.get i).get = gs.get i
      exact List.ofFn_get _
    rw [← hofFn]
    exact List.mem_ofFn.mpr ⟨k, rfl⟩
  refine ⟨B, e, fun i => ((gs.get i).head (hgne i)).memberWeakClass 0, ?_, ?_, ?_, ?_⟩
  · change ((List.ofFn (KPMultisegmentOrdering.flatten _ _).segments :
      List (KPCuspidalSegment.{u, u} hn hA K H c D ε)) : KPMultisegment.{u, u} hn hA K H c D ε) = _
    rw [hflat, ← hcoe]
    exact Multiset.coe_eq_coe.mpr (List.reverse_perm gs).flatten
  · rw [KPMultisegmentOrdering.isPrecedenceOrdered_iff_pairwise, hflat, List.pairwise_flatten,
      List.pairwise_reverse]
    refine ⟨fun g hg => List.pairwise_of_forall_mem_list fun Δ hΔ Γ hΓ hprec => ?_,
      hpair.imp fun h Δ hΔ Γ hΓ hprec => ?_⟩
    · have hg' := List.mem_reverse.mp hg
      have hnorm : segmentFirstMemberNorm a Δ = segmentFirstMemberNorm a Γ :=
        KPCuspidalSegment.norm_memberScalarValue_eq_of_memberWeakClass_eq
          (hsame g hg' Δ hΔ Γ hΓ) a
      exact (segmentFirstMemberNorm_lt_of_weaklyPrecedes hExp a ha hprec).ne hnorm.symm
    · exact (not_lt_of_ge (neg_le_neg_iff.mp (h Γ hΓ Δ hΔ).2))
        (segmentFirstMemberNorm_lt_of_weaklyPrecedes hExp a ha hprec)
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
    exact hlab (KPCuspidalSegment.firstWeakClass_eq_of_memberWeakClass_eq a ha ht
      (neg_le_neg_iff.mp hle)).symm

end Langlands.KazhdanPatterson
