# Cyclic product transfer from class function pairings

`CyclicProductClassMatching` concerns second countable locally compact Hausdorff groups $G,H$ with two-sided Haar measures $\mu,\eta$ and Borel measurable structures. Let $j:K\to G$ be a continuous homomorphism from a second countable compact Hausdorff group with left invariant Borel probability. Suppose that $j(K)$ realizes all conjugacies in $G$. A topological group isomorphism $\kappa:H\to G^{m+1}$ identifies a continuous endomorphism $\sigma$ with the cyclic shift sending $(x_0,\ldots,x_m)$ to $(x_1,\ldots,x_m,x_0)$. Write $P$ for the ordered product of the coordinates of $\kappa$.

Suppose $f\in C_c(G,\mathbb C)$ and $\varphi\in C_c(H,\mathbb C)$ satisfy
$$
\int_G f(x)q(x)\,d\mu(x)=\int_H \varphi(y)q(P(y))\,d\eta(y)
$$
for every continuous compactly supported class function $q$. For any $\delta\in H$, use two-sided Haar measures on the twisted centralizer of $\delta$ and the ordinary centralizer of $P(\delta)$ corresponding by projection to coordinate zero, and compatible quotient measures. The statement asserts equality of the twisted orbital integral of $\varphi$ at $\delta$ and the ordinary orbital integral of $f$ at $P(\delta)$.

This implication is derived for the real charts in the geometric comparison of Clozel, *The fundamental lemma for stable base change*, Duke Math. J. 61 (1990), pp. 288–291. It combines compact conjugation averaging with `cyclicProductOrbitalIntegral_eq_splitFiberIntegral`. The two ambient Haar measures may be normalized independently because the factor relating $\kappa_*\eta$ to product measure enters both the pushforward pairing and the quotient integral.
