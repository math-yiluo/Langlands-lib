# From cancellation of multipliers to vanishing of the regular sum

`recollementOrbit` proves `RecollementOrbitStatement`, the reduction in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VI.6.10, pp. 726–728.

First evaluate the sum of the transported distributions at a test $\phi$.
Linearity gives $D(\sum_z m_z\phi)$. On the stable neighborhood in (16),
the evaluation of this test sum is the product of $\sum_z\widetilde\lambda_z$
with the evaluation of $\phi$. It vanishes there, so the support property
makes the distribution value zero. This is `RecollementOrbit.transport_sum`.

Take a base parameter $s$ with $t(s)\ne 0$. The sum of its transported
distributions is also zero in the indicated subspace $S$ by injectivity of
the inclusion. The weight is constant on $Zs$. Pulling it out and using
linearity of $A$ gives
$$
 \sum_{z\in Z}t(zs)=w(s) A\left(\sum_{z\in Z}D\circ m_z\right)=0.
$$
If an orbit meets the support, right multiplication in $Z$ reindexes its
sum to the sum based at a point of the support. Otherwise every term is
zero. Thus every orbit sum vanishes.

For the full sum the proof interchanges summation over $Z$ and the
parameter group $B$. Each translate of $t$ has finite support because
translation is a bijection of $B$. Each translated sum equals the original
one. Summing the orbit identities thus gives $|Z|\sum_{s\in B} t(s)=0$.
The order of the subgroup is nonzero in $\mathbb C$, proving the result.
