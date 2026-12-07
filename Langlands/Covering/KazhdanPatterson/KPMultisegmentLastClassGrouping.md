# Grouping the segments of a multisegment by the class of their last members

Module `Langlands.Covering.KazhdanPatterson.KPMultisegmentLastClassGrouping`.

## Setting

Kazhdan–Patterson covers of `GL_s(F)` given by the family of cocycles
`(K s).pointwiseMul (determinantTwist H c)` with local splitting data `D s`, genuine with respect
to the faithful character `ε` of `μ_n`. Segments are cuspidal segments
(`KPCuspidalSegment`), multisegments are multisets of them, and an ordering of a multisegment of
rank `r` is a `KPMultisegmentOrdering r`. Members of segments are compared through their weak
classes (`KPCuspidalSegment.memberWeakClass`, with values in `KPWeakClass`).

Mínguez and Sécherre (*Représentations banales de GL_m(D)*, Compositio Math. 149 (2013), §5.3,
(5.3)) group the segments of a multisegment by their final extremity. For the covers the groups
are formed by the weak class of the last member. This module constructs that grouping, ordered
so that the concatenated ordering satisfies the condition of Kaplan, Lapid and Zou, Theorem 7.5
(`KPMultisegmentOrdering.IsPrecedenceOrdered`: no segment weakly precedes a later one).

## Declarations

* `List.exists_labelGroups f key hkey l` (in the namespace `Langlands.KazhdanPatterson`): let
  `f` be a label on `α` and `key : α → ℝ` a function that is constant on each label class. Every
  list `l` is, up to permutation, the concatenation of a list `gs` of nonempty groups such that
  `f` is constant on each group, and for groups `g` before `g'` in `gs` and `a ∈ g`, `b ∈ g'`,
  the labels differ, `f a ≠ f b`, and `key a ≤ key b`. Proof: the groups are the filters
  `l.filter (f · = y)` for the labels `y` of `l` without repetition (`List.dedup`), sorted by the
  key of their elements (`List.mergeSort`); the concatenation is a permutation of `l` because
  every element of `l` lies in exactly one filter (the private lemma
  `perm_flatten_map_filter`, by counting occurrences).
* `KPCuspidalSegment.rank_eq_of_memberWeakClass_eq`: members of two segments of the same weak
  class force equal cuspidal ranks, since a weak class records the cuspidal rank as its first
  component.
* `KPCuspidalSegment.lastWeakClass Δ` (definition): the weak class of the last member of `Δ`, the
  member at position `Δ.val.length - 1`. The condition `KPMultisegmentOrdering.HasCommonLastClass
  d x` says that `(d.segments i).lastWeakClass = x` for every `i`, which holds by definition.
* `KPCuspidalSegment.not_isWeaklyLinked_of_lastWeakClass_eq`: assume that the reducibility
  exponent is determined by the base class (`KPReducibilityExponentUnique`). Two cuspidal
  segments with the same last weak class are not weakly linked. Proof: choose `a ∈ Fˣ` with
  normalized absolute value `< 1` (`exists_scalar_abs_lt_one`). The scalar norm at the last member
  (`segmentLastMemberNorm a`) depends only on the weak class of that member
  (`KPCuspidalSegment.norm_memberScalarValue_eq_of_memberWeakClass_eq`), so it agrees on the two
  segments. Linked segments are ordered by weak precedence
  (`KPCuspidalSegment.IsWeaklyLinked.weaklyPrecedes_or_weaklyPrecedes`), and weak precedence
  strictly decreases this norm (`segmentLastMemberNorm_lt_of_weaklyPrecedes`).
* `KPCuspidalSegment.lastWeakClass_eq_of_memberWeakClass_eq a ha`: let `a ∈ Fˣ` have normalized
  absolute value `< 1`. If the member of `Γ` at a position `t < Γ.val.length` has weak class
  `Δ.lastWeakClass`, and the scalar norm at the last member of `Δ` is at most that at the last
  member of `Γ`, then `Γ.lastWeakClass = Δ.lastWeakClass`. Proof: the scalar norms of the members
  of `Γ` decrease strictly with the position
  (`KPCuspidalSegment.memberScalarNorm_strictAnti`), so a position `t` before the last one would
  give the last member of `Γ` a norm smaller than that of the last member of `Δ`; hence `t` is
  the last position.
* `KPMultisegmentOrdering.exists_lastClassGrouping hExp d`: assume that base weakly equivalent
  cuspidal segments have the same exponent (`hExp`). For every ordering `d` of rank `r` there are
  a block shape `C` of `r`, orderings `e i` of rank `C.size i` and weak classes `x i` such that
  1. the concatenation `KPMultisegmentOrdering.flatten C e` is an ordering of the multisegment of
     `d`;
  2. it satisfies `IsPrecedenceOrdered`;
  3. every `e i` satisfies `HasCommonLastClass (x i)`;
  4. for `i < j`, the class `x i` does not occur in the cuspidal word of `e j`
     (`KPMultisegmentOrdering.cuspidalWord`), that is, it is the class of no member of a segment
     of `e j`.

  Proof: fix `a` as above and apply `List.exists_labelGroups` to the list of segments of `d`, with
  label `lastWeakClass` and key `segmentLastMemberNorm a` (constant on label classes by
  `norm_memberScalarValue_eq_of_memberWeakClass_eq`). The groups give `C = kpGroupShape gs` and
  `e = kpGroupOrdering gs`, whose concatenation lists `gs.flatten`
  (`ofFn_flatten_kpGroupOrdering`); its multisegment is that of `d` because `gs.flatten` is a
  permutation of the segments of `d`, and its degrees add up to `r`
  (`KPMultisegment.sum_degree_flatten`). The class `x i` is the last weak class of the first
  segment of the `i`-th group. Precedence order: weak precedence of `Δ` before `Γ` would make the
  key of `Γ` strictly smaller than that of `Δ` (`segmentLastMemberNorm_lt_of_weaklyPrecedes`),
  which is impossible inside a group (equal keys) and for `Δ` in an earlier group (smaller or
  equal key). Condition 4: a member of a segment `Γ` of a later group with class `x i` is the
  last member of `Γ` by `lastWeakClass_eq_of_memberWeakClass_eq` (the key of the earlier group is
  at most that of `Γ`), so `Γ` would have the label `x i` of the earlier group, which the groups
  exclude.

The scalar norm `segmentLastMemberNorm a` is the absolute value of the scalar by which the lift
of the scalar matrix `a ^ n` acts on the last member (`scalarPowerClassValue`). Along a segment
it decreases strictly with the position (`KPCuspidalSegment.memberScalarNorm_strictAnti`), so it
plays the role of the real part of the final extremity in the ordering of the groups.

## Sources

* A. Mínguez, V. Sécherre, *Représentations banales de GL_m(D)*, Compositio Math. 149 (2013),
  §5.3, (5.3) (printed p. 690): grouping of the segments of a multisegment by their final
  extremity.
* E. Kaplan, E. Lapid, J. Zou, *Classification of irreducible representations of metaplectic
  covers of the general linear group over a non-archimedean local field*, Theorem 7.5 (printed
  p. 1084): the condition on the enumeration of a multisegment.
