# A discrete discrepancy dominated by a continuous distribution

`KPSphericalPolynomialBound x t c b` requires unconditional summability of
the complex coefficients $c_i$ and a finite positive measure $\mu$ on the
real line concentrated on $[0,1]$ giving each singleton mass zero. For every
real polynomial $Q$ the same measure must give

$$
 \left|\sum_i Q(x_i)c_i-Q(t)b\right|\le \int |Q(a)|\,d\mu(a).
$$

`KPSphericalPolynomialBound.hasSum` assumes also $x_i,t\in[0,1]$ and proves
that $\sum_i c_i=b$ in the `HasSum` sense.

## Proof

For $y\in[0,1]$ the polynomial `kpSphericalPeak` is $1-(X-y)^2$. It takes
values in $[0,1]$ on this interval, attaining one only at $y$. Apply the
bound to its successive powers. Dominated convergence with majorant one
makes the integral tend to zero because $\mu(\{y\})=0$. On the discrete
side, dominated convergence with majorant $|c_i|$ retains precisely the
terms at $x_i=y$. Thus the sum on this fibre is $b$ if $y=t$ and zero
otherwise. The same description holds off the interval by empty support.
`HasSum.tsum_fiberwise` adds all the fibres back together, without any
assumption on the cardinality of the index type or distinctness of the
coordinates.

## Origin

This is an internal estimate motivated by the single spherical variable in
Y. Z. Flicker, *Automorphic forms on covering groups of GL(2)*, §4.2,
pp. 167–170, especially Lemmas 1 and 2 on p. 168. For a real spherical
coordinate rescaled into the unit interval, the pushforward of the absolute
integrable density of the continuous discrepancy would give such a bound
if all coordinate fibres have measure zero. The lemma assumes the bound
and uses no automorphic or trace formula hypothesis.
