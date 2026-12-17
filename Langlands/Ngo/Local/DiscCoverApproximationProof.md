# Uniform equivariant approximation after extension of constants

`Langlands.Ngo.Local.discCoverApproximation` proves
[`DiscCoverApproximationStatement`](DiscCoverApproximation.md). The motivating
case is the comparison of cameral covers with their Weyl group actions in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, pp. 43–44, Lemma 3.5.2
(`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
Here the family is any finite flat $\pi:T\to C$ equipped with a fibre-preserving
operation parametrized by a finite flat scheme over the disc.

## Choosing the exponent

Set $R=k_v[[t]]$, $S=\operatorname{Spec} R$ and $I=(t)$. The ring $R$ is a
DVR with fraction field $k_v((t))$. Completeness at its maximal ideal follows
from `MvPowerSeriesFactorial.isAdicComplete_maximalIdeal` with variable type
`Unit`. The given section $a:S\to C$ has generically étale cover, so
`DvrEquivariantApproximation.dvrEquivariantApproximation` applies. Its adic
index $j$ tests the quotient by $I^{j+1}$.

For $N_1>0$, apply the theorem at $m=N_1-1$ and obtain $n>m$. We take
$N=n+1>N_1$. This choice precedes the choice of any finite flat base change.
`PowerSeries.maximalIdeal_eq_span_X` identifies the ideal in the theorem's
tests and conclusions with $I$.

## Checking the congruence on every test scheme

For any finite extension $k'/k$, let $R'=R\otimes_k k'$ and let
$b:B=\operatorname{Spec}R'\to S$ be induced by $\varphi:R\to R'$.
Scalar extension of the finite-dimensional $k$-vector space $k'$ makes $R'$
finite and flat over $R$. Thus `IsFinite.SpecMap_iff` and `Flat.SpecMap_iff`
give the required properties of $b$ on the whole extended disc.

Suppose $z:Z\to B$ is a test map for which $b\circ z$ factors through
$\operatorname{Spec}(R/I^N)$. In `factors_discReduction`, the pullback square
`isPullback_quotientSpecMap` gives a factorization of $z$ through
$\operatorname{Spec}(R'/(IR')^N)$. Since $IR'=(\varphi(t))$, the projection
from this scheme to $B$ is exactly `discReduction` at exponent $N$.
Precomposing the assumed equality on this quotient with the factorization
gives $a'\circ z=a\circ b\circ z$.

The DVR theorem now supplies the equivariant isomorphism over $B$, its
canonical reductions through exponent $m+1=N_1$, and the compatible
isomorphisms after every further restriction $D\to B$.
