# Correcting a conjugator by a local square root

The proof of `skewOrbitClosed` begins with the strict derivative of $s\mapsto s^2$ at $1$. It is multiplication by $2$, a continuous linear equivalence. The inverse function theorem gives a local inverse tending to $1$. Since units are open, its values near $1$ lift to units with the same convergence.

Fix $x\in A$ and choose a small nonzero scalar $t$ such that $u=1+tx$ is a unit. Commuting with $u$ is equivalent to commuting with $x$. If $b$ is sufficiently near $1$, fixed by $\sigma$ and commuting with $x$, let $s$ be the local square root. Both $\sigma(s)$ and $usu^{-1}$ stay in the domain of injectivity and square to $b$. Thus $s$ is fixed by $\sigma$ and commutes with $x$.

Suppose $gx=yg$ for skew elements $x,y$ and a unit $g$ near $1$. Applying the involution gives $x\sigma(g)=\sigma(g)y$. Hence $b=\sigma(g)g$ is fixed and commutes with $x$. Put $k=gs^{-1}$ for the preceding root. From $g=ks$ and $\sigma(g)g=s^2$, cancellation gives $\sigma(k)k=1$. Also $kx=yk$. As $k$ tends to $1$, local coverage supplies an element of $H$ inducing this conjugation.

Now put $X=i(y)$, $S=i(H\cdot y)$, and $v(k)=k^{-1}Xk$. The preimage of $S$ under $v$ is closed. Indeed, for $k$ in its closure, $v(k)$ is skew by continuity. Choose $l$ in the preimage sufficiently near $k$. Then $l^{-1}k$ intertwines $v(k)$ and $v(l)$, so the correction above gives an element of $H$ intertwining them. Acting by its inverse shows $v(k)\in S$.

By the quotient topology, the preimage of $S$ under the induced orbit map on the left centralizer quotient is closed. The separable annihilator makes this induced map a closed embedding by `UnitConjugation.isClosedEmbedding_orbitalPoint_of_separable`. Its image contains $S$, so $S$ is closed. Pulling back along the continuous injection $i$ proves the claim.
