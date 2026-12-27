# Stable fibres in the discrete column

Arthur, *A stable trace formula I*, §7, p. 99, (7.9)–(7.10),
uses the ordinary stable domain on the auxiliary groups and the
enlarged endoscopic domain on the principal term. In §8, pp. 112–113,
(8.14)–(8.15), the coefficient at a level is a sum over outside
parameters. This module derives the individual column expansions
of `UnitTest.Matches` from a fibre description of that sum and the
restriction of transfer rows.

## A single column

Let \(b(x)\) be an adelic coefficient, \(d(x)\) the restricted
transfer row for the chosen target, and \(\beta(\phi),\delta(\phi)\)
the corresponding local coefficient and transfer factor.
`ColumnFibres` requires disjoint sets \(X_\phi\) such that

* off their union, \(b(x)=0\) or \(d(x)=0\),
* on \(X_\phi\), \(d(x)=\delta(\phi)\),
* if \(\delta(\phi)\ne 0\), then
  \(\beta(\phi)=\sum_{x\in X_\phi} b(x)\).

`ColumnFibres.sum` reindexes a convergent sum of \(b(x)d(x)\)
by the disjoint union. Each inner sum is
\(\beta(\phi)\delta(\phi)\), directly by vanishing if the factor
is zero, and by pulling out the constant otherwise. This also
proves convergence of the local column.

## Application to the adelic subtraction

For `T : UnitTest`, `restrictRow` sums the row over representation
indices of the slice lying in some target pair. `restrictRow_eq`
computes this sum from a character expansion on `T.value` using
the zero and one evaluations. Thus the factor identity on each
fibre can be stated purely in terms of transfer matrices.

For each proper class the adelic indices in `child_sum` consist of
an auxiliary parameter above the target infinitesimal character
and a member of the stable subset there. `Lower` gives factorization
and stable support. `factor_expansion` computes the value on the
transferred test. Finiteness of the auxiliary parameter fibre,
assumed for each retained class, gives summability of the norms on
the disjoint union from the individual sums. The grouped residual
is evaluated at the shifted radius. In `principal_sum`,
`Lower.factors` and `delta_expansion` give the sum over **all**
principal indices without assuming the support conclusion at the
target.

`Branches.matching` applies `ColumnFibres.sum` to both calculations.
With zero transfer on the omitted proper classes, `Branches.diagonal`
then identifies the weighted discrete column with the sum over
outside target labels. The proper weights and unit principal weight
are those of `Retained`. The result still requires the isolating
test, the fibre and row identities, finite auxiliary parameter
fibres, the lower induction input and character compatibility.
It does not construct the endoscopic spectral domains.
