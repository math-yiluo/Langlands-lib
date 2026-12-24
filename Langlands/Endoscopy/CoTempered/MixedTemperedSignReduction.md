# Canonical cuspidal columns of an Arthur row

In the comparison from a tempered Arthur row to the row of the swapped
family in AGIKMS, Proposition 4.1.3, the exponent of the sign counts pairs
of infinitesimal Weil constituents. The geometric calculation
uses pairs of cuspidal columns on the general linear group. This module
constructs the translation between the two sets of labels for a row context
`r` and reduces the sign calculation to `TwistedAubert.ColumnWeylStatement`.

## The labels

`MixedOperators.RowContext.cuspidalPart` chooses the supercuspidal
correspondence supplied by `assemblyOfFull r.full`. The lemma
`cuspidalPart_spec` records both its correspondence property and the fact
that assembly gives the full correspondence of `r`.

`RowContext.weilColumns` sends an irreducible class of the common-closure
Weil subgroup to the cuspidal datum of its geometric representative. It
uses `GeometricColumn.weilColumns` for injectivity and the equality of
multisets with the cuspidal content of the row label, including multiplicities.
`RowContext.matched_weilDual` supplies compatibility with the pinned twist
for both ordinary and quadratic duality.

The label of a class can be computed with any geometric representative
and any supercuspidal correspondence in the same universes. In
`weilColumns_datum`, uniqueness in `supercuspidalCorrespondence` identifies
the maps, and `GeometricColumn.datum_eq` identifies the values on the two
representatives. In particular `weilColumns_ρ_eq` gives equality of the
label maps for two contexts over the same extension in the same universes.

## Reduction of the sign

`RowContext.temperedComparison_of_columnWeyl` applies `WeilColumns.tempered`
to those columns and the two properties of `cuspidalPart`. The latter theorem
collects the infinitesimal classes across the family before forming pairs,
identifies the swapped label with the singleton segments, and uses the
column Weyl data in the terminal comparison. Thus the exponent includes
pairs formed across different summands.

Quantifying over `r` gives `mixedTemperedSign_of_columnWeyl`. Its hypothesis
is `ColumnWeylStatement.{u,l,u}` and its conclusion is
`MixedTemperedSignStatement.{u,t,l}`.
