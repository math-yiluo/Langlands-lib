# Integral tests in paired cancellations

This module derives arithmetic restrictions from `HasKPPairedTrace` and
`HasKPIntegralSpan`. Let the two families be $\chi$ and $\psi$, and let
$B,W,D$ index the two single sums and the double sum, respectively. Take
the first target to be $\chi_j$.

An `IsKPIntegralProbe U χ j x` is an integer vector $x$ obtained by
applying the $\chi_k$ to a single test supported in $U$, with $x_j>0$.
`HasKPIntegralSpan.probe` obtains one if the restriction of $\chi_j$
is nonzero. Apply integral detection and change the sign if necessary.

## Rationality

`HasKPPairedScalar` records the three restricted sum identities. On their
respective loci the single sums are $c\chi_j(y)$ and $c q(t)$, where $q$
is the second target. On the product of the loci the double sum is
$-c\chi_j(y)q(t)$. By `HasKPPairedTrace.rational_scalar` these identities
hold for a common nonzero rational $c$ if the first family has integral
span. Indeed, evaluate `HasKPPairedTrace.common_scalar` at the integral
test above. The sum over $B$ has finite support on this test. Its integer
value divided by $x_j$ is $c$.

## Bound for negative contributions

`HasKPMixedCancellation.negative_bound` uses just the first orientation
of the mixed cancellation. Take any test $t$ at the second place for which
$d_k=\psi_k(t)$ are nonnegative integers. There is no support condition on
$t$. For each integral probe $x$, the set
$S=\{k\in D:x_k<0,\ d_k>0\}$ is finite. For every finite $l\subseteq W$,

$$
x_j\sum_{k\in l}d_k\ \le\ \sum_{k\in S}(-x_k)d_k.
$$

The mixed sum identity gives equality with $W$ and $D$ in place of $l$
and $S$ since both sums have finite support. The proof converts them to
integer sums on these supports. Restricting to $l$ can only decrease the
left side, and dropping nonpositive terms can only increase the right
side. This holds regardless of the sign of the common scalar.
