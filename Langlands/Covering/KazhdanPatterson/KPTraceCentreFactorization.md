# Factorization of split central averages for product tests

Let $q$ be a continuous surjective homomorphism from a restricted product of $G_i$ with levels $K_i$ to $H$ satisfying the coordinatewise centrality criterion of `KPTraceCentreCoordinates`. Let $e$ split $H$ as a product of an abelian group $P$ with $M$. The character $\omega$ of the centre of $M$ induces local central characters $\chi_i$ by `restriction`, using `single` and the second coordinate under $e$.

Suppose $k$ pulls back by $q$ to the product of local tests $f_i$, equal to one on $K_i$ for almost all $i$. Use continuous compactly supported tests and central reference functions $B,b_i$ with $B$ equal to the product of the $b_i$ on every central lift. Give each local centre a Haar measure $m_i$ for which $\int b_i=1$. Assume that outside a finite set
$$
f_i(zg)\chi_i(z)=b_i(z)\qquad(g\in K_i,\ z\in Z(G_i)).
$$
Then `split_product` evaluates the $\omega$-central average of the split average of $k$ at the second coordinate of $e(q(x))$. It equals
$$
\left(\prod_i \int_{Z(G_i)} f_i(zx_i)\chi_i(z)\,dm_i(z)\right)
\int_{Z(H)} B\,d\mu,
$$
where $\mu$ is `kpTraceSplitCentreMeasure` for the split and quotient centre measures. The hypotheses here do not assert nonvanishing of the last integral.

This is a specialization of `kpTraceSplitAverage_central_product`. Use the finite exceptional set for the displayed local condition enlarged by the places where $x_i$ is outside the level. Restricting $f_i$ to the translated closed centre gives a compactly supported continuous function. Lift each central element by `exists_lift` and apply `translate` to compute all the simultaneous translations. `single_tail` and the local condition give finite multiplicative support for the reference values. `character_product` handles the character on each translated lift, and `kpTraceRestrictedTest.finite` handles the test on the translated family multiplied by $x$.
