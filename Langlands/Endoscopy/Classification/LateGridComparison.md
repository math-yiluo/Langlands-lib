# Ordinary transfer from principal matches and ordered grids

`LateGridComparisonStatement` connects `LateCutGrid` to
`LateCutComparison` and `LateSquareProducts` for the Hecke setups used
by `LateChartInput`. This is a derived sufficient condition for the
product comparison in Arthur, *The Endoscopic Classification of
Representations*, Lemma 7.3.2 and (7.4.7)–(7.4.16), and Mok,
*Endoscopic classification of representations of quasi-split unitary
groups*, arXiv:1206.0882v5, §§8.3–8.4, especially (8.4.1)–(8.4.10).

Fix the ordinary class expansion data, the global assembly, its signs
and the transfers at the variable places. Use $s$ for the global Arthur
class. `GridTransfers` on variable tests $(f,t)$, ambient test $F$ and
outside vector $w$ asks for a common ordinary level, the classified
ordered lifts covering its active data and an actual match for $F$ on
each datum. The following two conditions describe the transferred tests.

* For the original datum, `PrincipalFactor` uses the extended character
  on a twisted test matching the specified local test via the principal
  embedding. `PrincipalClass` must hold on the ordinary transfer with
  value $w(s)$ times the product of those factors over the variable
  places. Its alternatives include the supplementary conditions for
  the Siegel comparisons.
* For each other datum, use a symmetric transfer and the two lower
  labels from a class product. `GridLifts` retains the stable lower
  formulas, the bijections of lifts and the identifications of both
  sides of each ordered partition from `CutLifts`. For the lift with
  cut $c$ require the actual lower tensor paired with $w(s+\bar c)$ to
  lie in `gridSpan` for its two lower functionals at $(f,t)$.

Assume both point character relations at the distinguished and
auxiliary keys. These conditions imply `CutComparison` on $F$ with
values $w(s+z)Y(z)$ for the normalized `variableProduct` $Y$.

At positive degree, also assume orbital matching on all allowed
representatives at the variable places. For every outside generator
formed from additional local tests and a remaining square, specify one
$w$ whose value at zero is the prescribed product of the local values
and remaining trace. For each tuple of variable squares, require the
pair of the resulting adelic test and $w$ to belong to the span of
`GridTransfers` pairs for that tuple. Then `AllGenerators` holds, with
a common normalized transfer product for all variable tests. The
statement does not construct the classified lifts, the principal or
lower global data, or the asserted membership for adelic tests.
