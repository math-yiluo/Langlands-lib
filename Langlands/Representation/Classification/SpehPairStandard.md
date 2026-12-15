# Products of two Speh heads as standard quotients

`IsStandardQuotient a X` says that some precedence-ordered datum of segment heads with
multisegment `a` has induced representation (a standard module of `a`) mapping onto `X`. It
is stable under isomorphisms and surjections, holds for Langlands heads
(`isStandardQuotient_of_isLanglandsHead`) and segment heads (`isStandardQuotient_single`),
and `IsStandardQuotient.prod` gives `X × Y` as a standard quotient of `a + b` when no
segment of `a` precedes a segment of `b`.

The main result is `isStandardQuotient_prod`: let `S` and `S'` be Langlands heads of the
centered multisegments of segments `Γ` and `Γ'`, of lengths `k`, `k'` and centers `c' ≤ c`.
Then `S × S'` is a quotient of a standard module of
`spehSegmentMultisegment Γ k + spehSegmentMultisegment Γ' k'`.

The proof is an induction on `k + k'` (`isStandardQuotient_prod_aux`):

- If `2(c - c')` is not an integer, or the top center of `Γ'` lies below the bottom center
  of `Γ` plus one, then no segment of the first multisegment precedes one of the second
  (`not_precedes_of_not_int`, `not_precedes_of_top_lt`) and `IsStandardQuotient.prod`
  applies.
- If `c = c'`, the product is irreducible (`prod_isIrreducible_of_hasCenter_eq`), so it is
  a Langlands head of the union (`isLanglandsHead_prod_of_isIrreducible`, which is Tadić's
  Corollary A.6(ii) through `A6iiDatum`).
- Otherwise the top Speh recurrence `exists_topStep` writes `S` as a quotient of
  `ν^((k-1)/2) γ × U`, or the bottom recurrence `exists_bottomStep` writes `S'` as a
  quotient of `U × ν^(-(k'-1)/2) γ'`, with `U` a Speh head of length one less. The
  induction hypothesis applies to `U × S'` (or `S × U`), associativity of the product
  (`prodAssocEquiv`) regroups, and the center bounds of `HasCenter.not_precedes_of_lt`
  show that the peeled segment precedes none of the others.

This is the standard-module step in the proof of Mœglin–Waldspurger, *Le spectre résiduel
de GL(n)*, Ann. Sci. ÉNS 22 (1989), §I.5, Lemma (ii), in the form of the Langlands
classification by multisegments.
