# The terminal degree on a full irreducible

These results justify choosing a single degree of the terminal complex
in the setting of AGIKMS v3, Appendix B.2–B.5. Let $H$ have index two
in $G$. Use a rational chart $E$ on $H$ matching a full terminal family.

`Matches.irreducibleRank` chooses a number $t$ such that restriction of a
full smooth irreducible to $H$ has finite length and Aubert rank $t$.
For an irreducible restriction, take the cardinality of an index for
its rational cuspidal support and apply `rationalAubertSupport_rank`.
Otherwise take a nonzero proper subrepresentation of the restriction.
It is irreducible by `irreducible_first`. The same support calculation
applies there, and `restrictionRank_of_pair` transfers the result to the
whole restriction using the exchanged complement. This gives the degree
$|\Delta|-t$ without assuming a common association class for the two
pieces.

`restrictionRank_hom_zero` applies to arbitrary smooth representations
with distinct restriction ranks. A nonzero map in the connected chart
would force a common irreducible subquotient. Its two series indices have
equal cardinalities by `series_card_eq` applied to the identity linear
equivalences of its terminal objects. Thus the chart map vanishes and so
does the original full intertwiner, whose underlying linear map is the
same. Applying this to the identity proves `restrictionRank_unique` for
every nonzero representation admitting a restriction rank.
