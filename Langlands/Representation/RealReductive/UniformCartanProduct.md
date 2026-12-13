# A uniform exponential product chart

For real continuous linear endomorphisms $P,L$ of the Lie algebra, `cartanExponentialProduct` is
$$
  A(L,X)=\exp(LX+X-PX)\exp(PX)\exp(-LX).
$$
This is an auxiliary construction for uniform conjugation near a Cartan. It separates the dependence on a group element $g$ from the local inversion problem.

## Uniform covering

`exists_nhds_cartanExponentialProduct` fixes $P$, a compact set $K$ of endomorphisms and a neighborhood $W$ of zero. It gives a neighborhood $U$ of the identity such that for every $L\in K$ each $u\in U$ equals $A(L,X)$ for some $X\in W$.

The proof uses the identity exponential chart $e$ and the map
$$
  (L,X)\longmapsto (L,e(A(L,X))).
$$
In the ambient algebra the exponential at zero and the local logarithm at one have identity strict derivative. The logarithm calculation uses `analyticAt_expSymm_one` from `ProductChartInverse` and the derivative of the inverse exponential. Projection to the Lie algebra fixes the three factors' initial velocities. Their sum in the $X$ variable is the identity, and variation of $L$ contributes zero when $X=0$. Thus the displayed map has identity strict derivative at every $(L,0)$.

Restrict the source by $X\in W$ and $A(L,X)$ in the chart source. The inverse function theorem puts $K\times\{0\}$ inside the interior of the image. The tube lemma gives a common neighborhood of zero in the second coordinate. Pulling it back inside the chart source proves the covering by chart injectivity.

## Conjugation

`exists_nhds_conj_exp_of_compact` uses the same $U$ for all $g$ admitting $L\in K$ with
$$
 (\operatorname{Ad}(g^{-1})-1)L=1-P.
$$
Indeed, conjugation equivariance of the exponential turns the first factor into $g^{-1}\exp(LX)g$. Thus $gu$ is conjugate by $\exp(LX)$ to $g\exp(PX)$ with $X\in W$. The proof requires no projection property for $P$.
