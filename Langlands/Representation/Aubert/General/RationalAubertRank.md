# The Aubert comparison on a full rank subcategory

AGIKMS v3, Appendix B, §B.2, pp. 158–159, defines $\mathrm{Rep}(G)_t$
by requiring each irreducible subquotient to occur in the induction of
an irreducible supercuspidal representation from a standard Levi of
simple-root cardinality $t$. The Levi can depend on the subquotient.
`rationalAubertRank` expresses this condition using `rationalAubertSeries`,
the standard rational specialization of `IsInCuspidalSeries`.
Every irreducible belongs to some series by rational cuspidal-series
existence. Membership at $I$ gives membership in the support category of
$I$ by the identity association.

If $|I|\ne t$, any morphism from the support category of $I$ to an object
of rank $t$ vanishes. Indeed, a common irreducible subquotient would
be supported both at $I$ and at some $J$ with $|J|=t$. Association of
cuspidal supports and invariance of cuspidality under conjugation give
an association between $I$ and $J$, which preserves cardinality.
`rationalAubertSupport_hom_zero` concludes by the criterion for vanishing
of morphisms between representations with disjoint constituents.

The terminal quotient functor `rationalAubertRankFunctor` uses removed-root
degree $r-t$, for $r$ the number of simple roots. At $t=|I|$ it is the
sharp functor at $I$ by definition. On any object of rank $t$, components
of all other ranks vanish because their inclusions vanish. On the remaining
components `rationalAubertSupportIso` applies. `glueSelectedBlockIsos`
uses the unique comparison of zero objects on the vanishing components
and glues the isomorphisms by `glueBlockIsos`. This gives
`rationalAubertRankIso`, a natural isomorphism between the assembled
functor and the terminal quotient on the full rank subcategory. It also
applies when there are several association classes of the specified rank.
