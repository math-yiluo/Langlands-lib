# The central remainder in the comparison of unipotent coefficients

Mezo, *Comparisons of general linear groups and their metaplectic coverings II*,
proof of Theorem A(ii), p. 571, separates the smaller centralizers from the
case of a scalar semisimple part in the full group. In that case the proof uses
a vanishing sum of orbital integrals. This module gives a conditional version
of that step for the descent formulas modelled on part I, §9, (29) and (30).

Fix a number field containing a primitive $n$th root of unity, $n>0$, a block
shape $B$ of rank $r$, a set $S$ of places and `CoefficientDescent` data for
linear and covering coefficients $a,b$. Assume Mezo's Assumption 1. The lemma
`linear_translate` proves invariance of $a$ under blockwise multiplication by
$n$th roots of unity on primary tuples. The two tuples have the same power,
so the support and linear centralizer agree by power compatibility. Scalar
multiplication preserves the unipotent orbit as well. In `linear_fiber`,
primary power conjugacy then gives $a([y])=a([x])$ whenever $x,y$ are primary
and $[y^n]=[x^n]$.

`CentralResidual` selects supported tuples with nonidentity unipotent orbit and
scalar semisimple part. `CentralVanishing` requires, when $B$ has one block,
a family of primary representatives with distinct power classes covering the
powers of all such tuples. The differences $b([x^n])-a([x])$ on this family
must give a vanishing sum in the sense of `PowerOrbitVanishing`, including
its measure hypotheses and testing against all compactly supported continuous
anti-genuine functions. The family may also include other primary tuples.

For $r>1$, `compare_central` uses separation of rational power classes to
annihilate each difference, then uses `linear_fiber` to pass to any residual
tuple. `nontrivialComparison_of_vanishing` combines this with the hypothesis
of equality of descended coefficients at supported nonidentity orbits in
proper Levis or with nonscalar semisimple part. Rewriting the covering
centralizer and unipotent orbit of the power gives `NontrivialComparison`,
which `CoefficientDescent.compare` uses to handle every primary tuple.
The distribution identity and the comparison on smaller centralizers are
hypotheses here. Passing from a Hecke identity to continuous tests would also
require justification.
