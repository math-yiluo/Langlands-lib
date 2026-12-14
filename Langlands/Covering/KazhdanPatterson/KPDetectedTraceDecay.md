# Spectral separation for decaying local values of distributions

`KPDetectedTraceDecayStatement` concerns finitely many distributions $T_j$ and complex scalars $u_j$. Suppose the sum of those $T_j$ with $u_j=u_i$ has a nonzero local value at a point $x$. Suppose also that, for all sufficiently large $k$, the distribution $\sum_j u_j^k T_j$ has a local value at $x$ and these values tend to zero. Then $|u_i|<1$.

This is a distributional version of the exponent argument in Flicker–Kazhdan, *Metaplectic correspondence*, §21. It allows the neighborhoods defining the local values to depend on $k$. The proof groups equal scalars. For each unwanted scalar $c$, take the difference between the shifted sequence and $c$ times the original sequence. Local values subtract on intersections of neighborhoods, and the values still tend to zero. After all other scalars have been removed, uniqueness of local values identifies the sequence eventually with a nonzero multiple of $u_i^k$.
