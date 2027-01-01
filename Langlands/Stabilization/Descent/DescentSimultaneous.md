# Simultaneous induction by dimension and nonstandard cost

`DescentSimultaneousStatement` formalizes the global triplet order in
Mœglin–Waldspurger, vol. 2, VI.1.1, p. 594, with the insertion of VI.5.6
in VI.5.8, pp. 703–704. Fix a set of spectral hosts for each number field
and a selection `M` of presentations for the good nonstandard triples and
sets of places. The dimension of a host is `X.dimSC`. The cost of a
nonstandard triple is `inductionBound`.

For a host of dimension $n$, `Steps.host` supplies the geometric reduction
inputs and the spectral hypotheses for the reduced family. Its two induction
hypotheses are `Hosts.Prior` and `M.Below (DescentRank.limit X)`. They give
the following ranges across all number fields.

| Host | Available hosts | Available costs |
| --- | --- | --- |
| Quasi-split inner | Quasi-split inner of dimension below $n$ | None |
| Particular, outside the first case | All of dimension below $n$ and quasi-split inner at $n$ | Below $n$ |
| All others | All of dimension below $n$ and quasi-split inner at $n$ | At most $n$ |

For a cost $n$, `Steps.cost` supplies `M.Factored n`, a decomposition of
every selected presentation at cost $n$. It can use `M.Below n` and
`Hosts.Ready n`. The latter gives the host conclusions below dimension $n$
and for the quasi-split inner and particular hosts at dimension $n$.
This is where comparison for exceptional classes from X.8.5(1), p. 1247,
can enter the auxiliary calculation of VII.9.7, pp. 931–932.

Assume these two constructions and the statements `DescentResidualStatement`,
`DescentSpectralStatement` and `NonstandardFactorizationStatement`. Then
every selected host is solved in the sense of `DescentSpectral.Host.Solved`,
including parameter comparison at its occurrences, and `M.Below n` holds
for every natural number $n$. The constructions remain hypotheses. The
statement concerns the given global triplets and presentations and does
not assert coverage of arbitrary systems or address the separate local
and $K$-triplet orders.
