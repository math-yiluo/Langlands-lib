# Expanding the weighted transfer on pure tensors

`nonstandardProductTransfer` proves
[`NonstandardProductTransferStatement`](NonstandardProductTransfer.md).
It isolates the product calculation in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VII.5.9,
pp. 831–832, for the matching near zero used in VII.9.7, p. 932.

Write $c_v(y_v)=d_v(y_v)^{-1}\delta_v(y_v)$ for the local coefficient.
Since $d(y)=\prod_v d_v(y_v)$, inversion and multiplication of finite
products give `Factors.weight_prod`, the equality of the tuple weight
with $\prod_v c_v(y_v)$. To prove `Factors.total_eq` it suffices to
compare the two linear maps on a pure tensor of auxiliary classes $a_v$.
Multilinearity gives
$$
  \bigotimes_v \left(\sum_{y_v\in Y_v} c_v(y_v) T_{v,y_v}(a_v)\right)
  = \sum_{y\in\prod_v Y_v}
      \left(\prod_v c_v(y_v)\right)
      \bigotimes_v T_{v,y_v}(a_v).
$$
The right side is `B.total` applied to that tensor.

For `Orbital.germs`, fix $v$ and $a_v$. The two stable orbital integrals
in `Orbital` equal the same sum on all rows with common parameter
sufficiently near zero. This gives `MatchesNear`. Subtract the weighted
sum of the branch representatives from the first test. The stable
orbital integrals of this difference vanish on the same neighborhood,
so it belongs to `stableKernel`. Passing to the quotient identifies
the first germ with the local transfer of $a_v$.

In `Orbital.formula`, the common parameters in `G` witness `D.near`.
Tensoring the first germ equalities and applying `total_eq` gives the
third coordinate of the triple in `B.Formula`. The chart extensions
from `Products` represent the two descended stable classes, so the triple
itself is a generator of `G.matched C E`. The local orbital identities
and the chart compatibility are hypotheses. The comparison of unipotent
distributions in VI.5.6, pp. 698–699, is a separate assertion.
