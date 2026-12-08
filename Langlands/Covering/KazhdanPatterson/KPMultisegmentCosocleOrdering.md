# Ordering genuine segment head products with a given quotient

The predicate `KPMultisegmentOrdering.IsCosocleQuotientList l ω X` says that
the list `l` enumerates segments of the degree of `X` and that an ordered
product of their heads with central character `ω` surjects onto `X`.

For the Hilbert-pairing family of Kazhdan–Patterson covers in positive rank,
`isCosocleQuotientList_adjacent_exchange` assumes
`KPSegmentSocleHeadStatement`, `KPProductAssociativityStatement`,
`KPOneBlockProductStatement`, `KPTwoSegmentProductStatement`, and
`KPProductConstituentFactorsStatement`. If the list gives a quotient
realization of an irreducible `X`, a weakly preceding adjacent pair can be
reversed or replaced by a list with strictly greater sum of squared degrees.
In both cases the new list gives a quotient realization of `X` at the
same central character.

The proof regroups the product into a block for the pair and singleton
blocks elsewhere. The irreducible block factors on the singletons are
isomorphic to their head products because each such product is irreducible.
For the pair, `hasCosocleExchange_of_weaklyPrecedes_pair` supplies the new
list and the quotient map for that block. Flattening the grouped induction
gives the new head product, and composing the surjections gives the quotient
onto `X`.

`exists_precedenceOrdered_of_isQuotientOfCosocleProduct` adds
`KPIrreducibleProductCommutationStatement` to the same hypotheses. It uses
commutation for unlinked pairs and the adjacent exchange for weakly
preceding pairs. Among the lists giving quotient realizations at `ω`,
`exists_ordered_of_local_replacements` first maximizes the sum of squared
segment degrees, then minimizes the number of precedence inversions.
The negative of the last-member norm is a strictly increasing key along
the precedence relation. The resulting list gives an enumeration with
`IsPrecedenceOrdered` and preserves the quotient `X` at `ω`.

The local exchange uses the two-segment product rules of
[Kaplan, Lapid, and Zou, Proposition 7.4](https://doi.org/10.1090/ert/659).
The selection of an ordered list follows the exhaustion argument of
[Mínguez and Sécherre, §5.7, printed pp. 692–694](https://doi.org/10.1112/S0010437X12000590).
