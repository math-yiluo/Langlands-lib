# The terminal comparison on a rank category in rational coordinates

For a rational realization $R$ of $G$, write $r$ for the number of simple
roots. Use the rank convention of `rationalAubertRank`. Each irreducible
subquotient, transported to the chart, must belong to some cuspidal series
indexed by a subset of cardinality $t$. The subset may vary. This is
`R.rankProperty t` on smooth representations and `R.finiteRank t` on the
finite-length category. The retained degree in removed-root coordinates is
$r-t$, with subtraction in the natural numbers. This is the terminal model
of AGIKMS, Appendix B, §§B.2 and B.4.

`RationalChart.removed` uses the standard parabolic, Levi and unipotent
subgroups indexed by the complementary sets of roots. The standard
semidirect decompositions, closedness, unimodularity and inclusion relations
give a `Complex.ParabolicFamily`. `RationalChart.rankIso` is the inverse of
`rationalAubertRankIso`, using this same family and the chart's root order.

For a concrete family $C$, `R.Matches C` asks for the three membership tests
under the chart isomorphism at every index. `Matches.rankIso` applies the
unit of the pullback equivalence, `FamilyChart.terminalIso`, then the rank
isomorphism on the chart. The result identifies the concrete degree $r-t$
terminal quotient with `R.aubertFunctor` on the entire rank category.
`Matches.finiteRankIso` restricts the result to finite length, with the
comparison taking values in smooth representations. For an index-two
extension `TerminalData.family` retains precisely the parabolics and the
ordering defining the connected part of the signed terminal quotient.
