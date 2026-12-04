# Weak labels of genuine multisegments

Kaplan, Lapid and Zou call two segments weakly equivalent when they can be written
`[a, b]_{ρ₁}` and `[a, b]_{ρ₂}` with `ρ₁` weakly equivalent to `ρ₂` (Definition 7.3,
printed p. 1082). Two multisegments are weakly equivalent when their segments can be
matched in weakly equivalent pairs, and the paper remarks that weak equivalence classes
of multisegments correspond to multisets of weak equivalence classes of segments (§7.2,
printed p. 1083). This module gives such a correspondence for the Library's genuine
cuspidal segments (`KPCuspidalSegment`) and multisegments (`KPMultisegment`), using an
explicit label: the number of positions of a segment together with the weak class of
its member at index `0`, tagged by its cuspidal rank. The label determines the weak
class of a segment under one premise on reducibility exponents, stated below.
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

## Declarations

- `KPIndexedWeakClass hn K H c D ε`: the type of pairs of a rank `r` and a weak
  equivalence class (`KPIrrTwistClass`) of irreducible genuine representations of the
  cover of `GL_r(F)` with the topology `(D r).topology`.

- `KPIndexedWeakClass.of X hX`: the pair of the rank of `X` and the weak class of the
  irreducible genuine representation `X`.

- `KPIndexedWeakClass.of_eq_of_iff`: `of X hX = of Y hY` exactly when the ranks agree
  and `X`, transported along the equality of ranks, is weakly equivalent
  (`IsKPWeaklyEquivalent`) to `Y`.

- `KPCuspidalSegment.weakLabel Δ`: the pair of the number of positions of `Δ` and
  `KPIndexedWeakClass.of` applied to the member of `Δ` at index `0`.

- `KPCuspidalSegment.weakLabel_eq_of_support_eq`: two presentations with the same support
  have the same label.

- `KPReducibilityExponentUnique.exponent_eq_of_isBaseWeaklyEquivalent`: under
  `KPReducibilityExponentUnique` (at most one positive reducibility exponent for each
  irreducible genuine representation of positive rank), two segments of the same rank
  whose bases are weakly equivalent (`KPCuspidalSegment.IsBaseWeaklyEquivalent`) have the
  same reducibility exponent.

- `KPCuspidalSegment.weakLabel_eq_iff hExp Δ Δ'`: `Δ.weakLabel = Δ'.weakLabel` exactly
  when `Δ` and `Δ'` are weakly equivalent (`KPCuspidalSegment.IsWeaklyEquivalent`). The
  premise `hExp` says that any two segments of the same rank with weakly equivalent bases
  have the same reducibility exponent; the previous lemma derives it from
  `KPReducibilityExponentUnique`.

- `KPMultisegment.isWeaklyEquivalent_iff_weakLabels_eq hExp m m'`: under the same
  premise, the multisegments `m` and `m'` are weakly equivalent
  (`KPMultisegment.IsWeaklyEquivalent`) exactly when the multisets of labels of their
  segments are equal.

## Proof

Equal tagged classes have equal ranks; after substituting the ranks, `Quotient.exact`
gives weak equivalence, and `Quotient.sound` gives the converse.

Two presentations with the same support have the same rank
(`KPSegment.rank_eq_of_support_subset`), the same number of positions (the support has
that many elements, `KPCuspidalSegment.support_ncard`), and isomorphic members at each
index (`KPCuspidalSegment.memberIsoOfSupportEq`). Isomorphic representations are weakly
equivalent, so the labels agree.

For the exponent lemma, the reducibility exponent of the first segment is also a
reducibility exponent of the base of the second, by
`IsKPReducibilityExponent.of_weakEquivalence`, and uniqueness identifies it with the
exponent of the second segment.

If the labels of `Δ` and `Δ'` agree, then the ranks and the numbers of positions agree
and the members at index `0` are weakly equivalent, so `Δ` and `Δ'` are weakly equivalent
by `KPCuspidalSegment.isWeaklyEquivalent_of_first_members`. Conversely, suppose that `δ`
and `δ'` are presentations of the supports of `Δ` and `Δ'` with the same first index `a`,
the same number of positions and weakly equivalent bases. By the first step of this
argument it suffices to compare the labels of `δ` and `δ'`. Their exponents agree by
`hExp`, so their members at index `0` are the twists of the two bases by the same real
power `ν ^ (s a)` of the absolute value of the determinant. Twisting by the same real
power preserves weak equivalence (`isKPWeaklyEquivalent_realPowerTwist`), after the
ranks are substituted.

For multisegments, `Multiset.rel_eq` and `Multiset.rel_map` rewrite equality of the
mapped multisets as the relation "equal labels" between the multisets of segments, and
the segment statement replaces it by weak equivalence of segments, which defines weak
equivalence of multisegments.
