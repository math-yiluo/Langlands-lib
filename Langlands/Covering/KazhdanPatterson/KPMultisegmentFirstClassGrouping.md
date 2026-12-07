# Grouping the segments of a multisegment by the class of their first members

Module `Langlands.Covering.KazhdanPatterson.KPMultisegmentFirstClassGrouping`.

## Setting

Kazhdan–Patterson covers of `GL_s(F)` given by the family of cocycles
`(K s).pointwiseMul (determinantTwist H c)` with local splitting data `D s`, genuine with respect
to the faithful character `ε` of `μ_n`. Segments are cuspidal segments
(`KPCuspidalSegment`), multisegments are multisets of them, and an ordering of a multisegment of
rank `r` is a `KPMultisegmentOrdering r`. Members of segments are compared through their weak
classes (`KPCuspidalSegment.memberWeakClass`, with values in `KPWeakClass`); the first member of
`Δ` is the member at position `0`.

Mínguez and Sécherre (*Représentations banales de GL_m(D)*, Compositio Math. 149 (2013), §5.3)
prove that the socle of `Z(Δ1) × ⋯ × Z(Δk)` is irreducible by grouping the segments by their
final extremity ((5.2)–(5.4)). Kaplan, Lapid and Zou (Theorem 7.5) state the irreducibility of
both the socle of the product of the `Z(Δi)` and the cosocle of the product of the heads
`L(Δi)`, and say that it is proved as in Mínguez–Sécherre. For the cosocle of a product of heads,
the argument used here groups the segments by their initial extremity instead; for the covers
the groups are formed by the weak class of the first member. This
module is the counterpart of `KPMultisegmentLastClassGrouping` (grouping by the class of the last
member): it constructs the grouping by first members, listed so that the concatenation of the
groups in the reverse order of the block shape satisfies the condition of Kaplan, Lapid and Zou,
Theorem 7.5 (`KPMultisegmentOrdering.IsPrecedenceOrdered`: no segment weakly precedes a later
one). The reverse order is the one in which the product of segment heads along the groups is
compared with the opposite product through the reversed-product statement.

## Declarations

* `KPCuspidalSegment.not_isWeaklyLinked_of_firstWeakClass_eq hUnique h`: assume that the
  reducibility exponent is determined by the base class (`KPReducibilityExponentUnique`). Two
  cuspidal segments whose first members have the same weak class are not weakly linked. Proof:
  choose `a ∈ Fˣ` with normalized absolute value `< 1` (`exists_scalar_abs_lt_one`). The scalar
  norm at the first member (`segmentFirstMemberNorm a`) depends only on the weak class of that
  member (`KPCuspidalSegment.norm_memberScalarValue_eq_of_memberWeakClass_eq`), so it agrees on
  the two segments. Linked segments are ordered by weak precedence
  (`KPCuspidalSegment.IsWeaklyLinked.weaklyPrecedes_or_weaklyPrecedes`), and if `Δ` weakly
  precedes `Γ` then the first-member norm of `Γ` is strictly smaller than that of `Δ`
  (`segmentFirstMemberNorm_lt_of_weaklyPrecedes`).
* `KPCuspidalSegment.firstWeakClass_eq_of_memberWeakClass_eq a ha ht hle`: let `a ∈ Fˣ` have
  normalized absolute value `< 1`. If the member of `Γ` at a position `t` has the weak class of
  the first member of `Δ`, and the scalar norm at the first member of `Γ` is at most that at the
  first member of `Δ`, then the first members of `Γ` and `Δ` have the same weak class. Proof: the
  member at position `t` has the same scalar norm as the first member of `Δ`; the scalar norms of
  the members of `Γ` decrease strictly with the position
  (`KPCuspidalSegment.memberScalarNorm_strictAnti`), so `t > 0` would give the first member of
  `Γ` a norm larger than that of the first member of `Δ`. Hence `t = 0`.
* `KPMultisegmentOrdering.exists_firstClassGrouping hExp d`: assume that base weakly equivalent
  cuspidal segments have the same exponent (`hExp`). For every ordering `d` of rank `r` there are
  a block shape `B` of `r`, orderings `e i` of rank `B.size i` and weak classes `y i` such that
  1. the concatenation `KPMultisegmentOrdering.flatten B.reverse (fun i => e i.rev)` of the
     groups, taken in the reverse order of `B`, is an ordering of the multisegment of `d`;
  2. this concatenation satisfies `IsPrecedenceOrdered`;
  3. every `e i` satisfies `HasCommonFirstClass (y i)`: the first member of each of its segments
     has weak class `y i`;
  4. for `i < j`, the class `y i` does not occur in the cuspidal word of `e j`
     (`KPMultisegmentOrdering.cuspidalWord`), that is, it is the class of no member of a segment
     of `e j`.

  Proof: fix `a` as above and apply `List.exists_labelGroups` (from
  `KPMultisegmentLastClassGrouping`) to the list of segments of `d`, with label the weak class of
  the first member and key `-segmentFirstMemberNorm a` (constant on label classes by
  `norm_memberScalarValue_eq_of_memberWeakClass_eq`). This gives groups `gs` with distinct labels
  whose first-member norms decrease weakly from group to group. They give `B = kpGroupShape gs`
  and `e = kpGroupOrdering gs`; the concatenation along `B.reverse` of `e ∘ Fin.rev` lists
  `gs.reverse.flatten` (`KPMultisegmentOrdering.ofFn_flatten` and the fact that listing a
  function composed with `Fin.rev` reverses the list). Its multisegment is that of `d` because
  `gs.reverse.flatten` is a permutation of the segments of `d`, and the degrees add up to `r`
  (`KPMultisegment.sum_degree_flatten`). The class `y i` is the first-member class of the first
  segment of the `i`-th group. Precedence order (`isPrecedenceOrdered_iff_pairwise`): if `Δ` comes
  before `Γ` and weakly precedes it, then the first-member norm of `Γ` is strictly smaller than
  that of `Δ`. This is impossible inside a group, where the norms are equal, and also when `Δ`
  lies in an earlier group of the reversed list, whose norm is at most that of `Γ`. Condition 4:
  a member of a segment `Γ` of a later group `e j` with class `y i` forces, by
  `firstWeakClass_eq_of_memberWeakClass_eq` (the norm of `Γ` is at most that of the earlier group
  `i`), the first member of `Γ` to have class `y i`, so the label of group `j` would equal that
  of group `i`, which the grouping excludes.

The scalar norm `segmentFirstMemberNorm a` is the absolute value of the scalar by which the lift
of the scalar matrix `a ^ n` acts on the first member. Along a segment it decreases strictly with
the position, so it plays the role of the real part of the initial extremity in the ordering of
the groups.

## Sources

* A. Mínguez, V. Sécherre, *Représentations banales de GL_m(D)*, Compositio Math. 149 (2013),
  §5.3, (5.2)–(5.4) (printed p. 690): grouping of the segments of a multisegment by their final
  extremity; the grouping by first members here is the analogous construction for initial
  extremities.
* E. Kaplan, E. Lapid, J. Zou, *Classification of irreducible representations of metaplectic
  covers of the general linear group over a non-archimedean local field*, Theorem 7.5 (printed
  p. 1084): the condition on the enumeration of a multisegment, and the cosocle statement whose
  proof uses this grouping.
