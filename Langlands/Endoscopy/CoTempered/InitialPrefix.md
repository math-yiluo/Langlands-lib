# Carrying earlier factors through a filtered Jacquet column

In the ordered induction for AGIKMS, arXiv:2410.13504v3, Lemma 7.2.2(2), printed pp. 122–124, a Jacquet calculation on a residual group may be used with earlier GL factors still attached. `InitialPrefixStatement` gives the following derived transfer principle.

Let $G$ be a Hausdorff locally compact totally disconnected topological group, $M,R$ groups with topologies and $e:M\simeq G\times R$ a multiplicative homeomorphism. Fix an admissible irreducible smooth complex representation $\xi$ of $G$. The functor `pack` takes $A$ to $F(A)=e^*(\xi\boxtimes A)$. It preserves finite length, short exact sequences on finite-length objects and irreducibility. In particular there is a map $u$ on simple classes taking $[A]$ to $[F(A)]$.

For a packet table, a residual group index $H$ and a map $t$ from the labels at $H$ to simple $R$-classes, write $\mathrm{read}_t$ for `InitialFiber.read`. Fix a finite-length smooth complex $R$-module $X$ and a vector $x$ of natural table multiplicities. Take tests $P,Q$ on simple classes of $R,M$ respectively. Assume $Q(u([A]))\iff P([A])$ for every irreducible subquotient $A$ of $X$. Then
$$
\operatorname{factors}(X)\big|_P=\mathrm{read}_t(x)
\quad\Longrightarrow\quad
\operatorname{factors}(F(X))\big|_Q=\mathrm{read}_{u\circ t}(x).
$$
The tests need only agree on the support indicated above. This formulation leaves the particular coordinate comparison to the application.
