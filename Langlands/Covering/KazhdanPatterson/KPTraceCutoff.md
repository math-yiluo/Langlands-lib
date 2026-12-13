# Compact cutoffs for central periodization

Let $\Lambda$ be a discrete subgroup of a second countable locally compact Hausdorff group $Z$. Suppose some compact set meets every left coset $\Lambda z$. A `kpTraceCutoff` is a continuous compactly supported complex weight $w$ such that $\sum_{a\in\Lambda}w(az)=1$ everywhere. To produce one, use `exists_continuous_isNormalizingFunction` with counting measure. Its support bound over the compact set of representatives gives a single compact support bound on $Z$. Coercing the nonnegative weight to complex values preserves the sum.

For continuous compactly supported $F$, `kpTraceCutoffIntegral` integrates $w(z)F(az)$ against a measure on $Z$. For a left invariant measure finite on compact sets, `kpTraceCutoff.sum_integral` sums these integrals over $a\in\Lambda$ to give the integral of $F$. Change variables to integrate $w(a^{-1}z)F(z)$. Only the intersection of $\Lambda$ with the product of the closed support of $F$ and the inverse closed support of $w$ contributes. This is finite by discreteness and closedness. The finite sum passes through the integral and the weights sum to one by inversion on $\Lambda$.

For a continuous homomorphism $j:Z\to G$ and a continuous character $\omega$, `kpTraceCutoffAverage` integrates $w(z)f(j(z)g)\omega(z)$. This preserves continuity and compact support by uniform compact support in the integration variable and a product bound on the resulting support. When $j$ is a closed embedding, $j(\Lambda)$ is central and $\omega$ is trivial on $\Lambda$, `kpTraceCutoffAverage_sum` gives

$$
\sum_{a\in\Lambda}\operatorname{kpTraceCutoffAverage}(j,\omega,\mu,w,f)(j(a)g)
=\int_Z f(j(z)g)\omega(z)\,d\mu(z).
$$

Indeed the closed embedding makes the function of $z$ on the right compactly supported, and the character and centrality conditions identify the left side with the translated integral sum above. The finite support assertion here is for each fixed $g$.
