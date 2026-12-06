# Orientation of weakly linked genuine cuspidal segments

Kaplan, Lapid and Zou, *Classification of irreducible representations of metaplectic covers
of the general linear group over a non-archimedean local field*, Representation Theory 27
(2023), 1041–1087, p. 1083 (PDF p. 43), define weak linking and weak precedence of two
segments by replacing the first segment by a weakly equivalent one (Definition 7.3 and the
paragraph after it). They remark that two segments are weakly linked if and only if one of
them weakly precedes the other. This module proves the forward direction of that remark for
the genuine cuspidal segments `KPCuspidalSegment` of a family of covers
`(K s).pointwiseMul (determinantTwist H c)`. It assumes `KPReducibilityExponentUnique`,
that the positive reducibility exponent of an irreducible base is unique. For the converse
direction, `KPCuspidalSegment.WeaklyPrecedes.isWeaklyLinked` in `KPSegmentRelations` gives
`Δ.IsWeaklyLinked Γ` from `Δ.WeaklyPrecedes Γ`; starting from `Γ.WeaklyPrecedes Δ` it gives
`Γ.IsWeaklyLinked Δ`, so the full converse would also use symmetry of weak linkage, which
this module does not prove.
The declarations are in the namespace `Langlands.KazhdanPatterson`. The variable block
writes `_root_.Langlands.KazhdanPatterson.determinantTwist H c` with its full name, as
`KPSegmentPrecedenceDuality` does, so that the name cannot resolve to another
declaration.

## Definition

`KPWeakLinkOrientation hn hA K H c D ε` is the proposition that for any two cuspidal
segments `Δ` and `Γ` of the family, if `Δ` and `Γ` are weakly linked
(`KPCuspidalSegment.IsWeaklyLinked`), then `Δ` weakly precedes `Γ` or `Γ` weakly precedes
`Δ` (`KPCuspidalSegment.WeaklyPrecedes`). It is the forward direction of the remark of
Kaplan, Lapid and Zou quoted above. The comparison of ordered products
`KPMultisegmentOrdering.IsProductOf.nonempty_iso_of_sameSegments` in
`KPMultisegmentEnumerationIndependence` takes this property, written out, as its hypothesis
`hlink`.

## Statements

All three theorems assume `[NeZero n]` and `KPReducibilityExponentUnique hn hA K H c D ε`.

- `KPCuspidalSegment.IsWeaklyEquivalent.symm_of_unique`: if `Δ` is weakly equivalent to
  `Γ`, then `Γ` is weakly equivalent to `Δ`.
- `KPCuspidalSegment.IsWeaklyLinked.weaklyPrecedes_or_weaklyPrecedes`: if `Δ` and `Γ` are
  weakly linked, then `Δ` weakly precedes `Γ` or `Γ` weakly precedes `Δ`.
- `kpWeakLinkOrientation_of_unique`: `KPWeakLinkOrientation hn hA K H c D ε` holds; it
  restates the previous theorem for all pairs of segments.

## Proofs

Symmetry. `KPReducibilityExponentUnique.exponent_eq_of_isBaseWeaklyEquivalent` turns
uniqueness into the statement that segments of the same rank with weakly equivalent bases
have the same exponent. Under this statement, `KPCuspidalSegment.weakLabel_eq_iff`
(`KPMultisegmentWeakLabels`) says that two segments are weakly equivalent exactly when
their weak labels are equal. Equality of labels is symmetric.

Orientation. Weak linking gives a segment `δ` weakly equivalent to `Δ` and linked to `Γ`.
By `KPCuspidalSegment.IsLinked.precedes_or_precedes` (`KPSegmentAlignment`), either `δ`
precedes `Γ` or `Γ` precedes `δ`.

- If `δ` precedes `Γ`, then `δ` itself shows that `Δ` weakly precedes `Γ`.
- If `Γ` precedes `δ`, then `δ` is weakly equivalent to `Δ` by the symmetry above. Next,
  `KPCuspidalSegment.IsWeaklyEquivalent.exists_determinantTwist_support`
  (`KPSegmentPrecedenceDuality`) gives a character `χ` of `Fˣ` with `χ x ^ n = 1`. Under
  `χ`, the support of `Δ` is the image of the support of `δ` by the twist of classes
  `KPSegment.supportClassDeterminantTwist`. The twist `Γ.determinantTwist … χ …` of `Γ`
  by `χ` is weakly equivalent to `Γ`. This follows from
  `KPCuspidalSegment.isWeaklyEquivalent_of_determinantTwist_support` and
  `KPSegment.support_determinantTwist` (`KPFiniteTwistSegment`). By
  `KPCuspidalSegment.Precedes.determinantTwist`, the twist of `Γ` precedes the twist of `δ`.
  The twist of `δ` has the same support as `Δ`. Hence
  `KPCuspidalSegment.Precedes.of_support_eq` shows that the twist of `Γ` precedes `Δ`, so
  `Γ` weakly precedes `Δ`.
