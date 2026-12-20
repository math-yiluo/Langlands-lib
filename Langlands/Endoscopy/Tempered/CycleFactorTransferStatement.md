# From a single twisted factor to a match on its cycle

`CycleFactorTransferStatement` gives the local matching test required in
`LeviProductTransferStatement` for a single cycle. The other Levi factors
can have arbitrary types. In particular, a classical residual factor need
not itself be a cycle.

## Transfer data

Fix a factor $i$, a single group $G$ with continuous twist $\theta$ and
Haar measure $\mu$, and a chart $\alpha:H_i\simeq G^{n+1}$. The twist of
$H_i$ in this chart sends $(x_0,\dots,x_n)$ to
$(x_1,\dots,x_n,\theta x_0)$. The chart carries the source measure to
product measure. For each parameter $\gamma$ and each entry $r$ in the
source list, put $\delta=O.\mathrm{point}(i,\gamma,r)$ and use the ordered
product

$$
\beta_{\gamma,r}=\alpha(\delta)_0\cdots\alpha(\delta)_n.
$$

`HasSingleTransfer` requires compatible quotient measures at these products,
Haar centralizer measures on both sides preserved by the centralizer
isomorphism, closed embedded single twisted orbits, and the weight identity
$O.\mathrm{weight}(i,\gamma,r)=\Delta(\gamma,\beta_{\gamma,r})$.
It uses the source list itself to index the single-group sums. For every
pair $(\varphi,z)$ in `Single`, it requires a target test $h$ such that
$S(h)=z$ and, for every $\gamma$,

$$
\sum_r \Delta(\gamma,\beta_{\gamma,r})
  O^{\theta}_{\beta_{\gamma,r}}(\varphi)=E.\mathrm{factorSum}(i,\gamma,h).
$$

Here $S$ is any linear evaluation on target tests, including a finite
weighted sum of distribution characters. To use this with endoscopic data
one must verify the representative lists, weights, measures and this
single-group matching property.

## Conclusion and origin

For each cycle test $f$ with $(f\circ\alpha^{-1},z)$ in `CycleMatch`, the
statement gives a single test $h$ with $S(h)=z$ and equality of the two
`factorSum` values at every parameter. On a tensor this follows from the
orbital integral formula for ordered convolution in
`BaseChange.cyclicProductConvolutionOrbitalIntegral_eq`. The integrability
in `LeviOrbitFamily` lets the two orbital sums respect linear combinations.
This accounts for all pairs in the span defining `CycleMatch`, including
cycles of length one.

This is a derived step for the product test calculation of AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, p. 30 and Lemma 6.3.1, pp. 106–107, applied to the
broader setting of Appendix D.2, pp. 181–182. The orientation of simple
descent is that of `CycleDescentStatement`. Reversing the coordinates in
Kaletha–Mínguez–Shin–White, arXiv:1409.3731, `chap1param.tex`, “Simple
descent for twisted endoscopy”, equations `eq:prelsimpconj` and
`eq:prelsimptf`, puts the twist in the last slot and the product in
increasing order. The weight identity is a hypothesis here.
