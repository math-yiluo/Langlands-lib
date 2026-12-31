# When nonstandard substitution is available in global descent

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VI.5.8, pp. 703–704, specifies the induction hypotheses.
VII.5.9, pp. 830–832, applies VI.5.6 to the two simply connected
groups in a descended diagram. VII.9.7, pp. 931–932, retains the
maximal contribution while using the comparison on the smaller terms.

`DescentRank.limit` is the **exclusive** upper endpoint for the cost
$N$ of a nonstandard comparison. With $n=\dim G_{\rm SC}$ it is

| Ambient triplet | Endpoint | Available costs |
| --- | ---: | --- |
| Quasi-split with inner twist | $0$ | None |
| Particular, outside the first case | $n$ | $N<n$ |
| All others | $n+1$ | $N\le n$ |

The last line only applies with the comparison through cost $n$
already available. This distinction matters even at $n=0$.

`DescentRankSubstitutionStatement` uses the numerical results
`DescentRankStatement`, `NonstandardBoundStatement` and
`DescentStrictStatement`. For a global parameter represented by $p$,
it assumes `DescentStrict.Geometry` for the triple in question.
This includes the realization of each positive-cost component in a
host with the specified Galois stabilizers, rank bounds and dimension
sum. A saturated component must give the full pinned folding and a
central torus coordinate modulo $(1-\theta)T$. These identifications
remain geometric hypotheses.

In positive dimension $N=n$ holds exactly when such a saturated
component exists (`DescentRank.Maximal`). This forces the parameter
to be exceptional. For a particular host one can therefore substitute
off the exceptional locus, and also at an exceptional parameter on
any row for which a maximal component has been excluded. Both uses
require $n>0$. No such restriction is needed for a general host in
the last line of the table.

For finite families of the `Presentations.Row` tests, the last
assertion applies `NonstandardSubstitutionStatement` at this endpoint.
It gives equality of the two evaluations row by row and in any
complex weighted sum, with the same local charts and measures.
