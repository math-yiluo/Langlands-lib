# Separation by torsion limits

This module gives a sufficient criterion for the cross terms in `ScalarCoordinateWeyl` to have absolute value one. It is an elementary step in the reduction to finite-order centralizers in Kazhdan–Patterson, *Towards a generalized Shimura correspondence* (1986), §5.

`tendsto_root_powers_of_scalar_limit` treats an invertible matrix $B$ over a topological field $L$. If $B^{q_j}$ tends to the scalar $x$ and $\sigma:L\to E$ is a continuous embedding into a normed field, then $a^{q_j}\to\sigma(x)$ for every root $a$ of the mapped characteristic polynomial. Take an eigenvector of the mapped matrix and divide a coordinate of its image by the corresponding nonzero coordinate of the eigenvector. The resulting continuous function evaluates on the powers to $a^{q_j}$.

`KPTorsionRootSeparation` concerns an ultrametric normed field $E$ and positive exponents $q_j$. If $a^{q_j}\to x$ and $b^{q_j}\to y$ for distinct $m$-th roots of unity with $m>0$ and $\|m\|=1$, then $\|1-a/b\|=1$.

`kpTorsionRootSeparation` passes to $z=a/b$ and $w=x/y$. The root $w$ has norm one and differs from one. If its residue were one, the vanishing sum $\sum_{k=0}^{m-1} w^k$ would reduce to the nonzero residue of $m$. Thus $\|1-w\|=1$. Choose a power $z^{q_j}$ within distance strictly less than one of $w$. The ultrametric inequality gives $\|z^{q_j}\|=\|1-z^{q_j}\|=1$, so $\|z\|=1$. Induction gives $\|1-z^k\|\leq\|1-z\|$ for every $k$, forcing the conclusion.
