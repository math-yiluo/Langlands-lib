# The canonical form on sums of opposite root spaces

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, arXiv:2410.13504v3, Appendix D.3, p. 185, define the canonical quadratic form on the sum of the geometric root spaces by an orthogonal sum over unordered opposite pairs. On a single pair its value is the scalar multiplying the coroot vector in the Lie bracket.

`IsBracketRootForm i D R emb Q` expresses this rule on a space $W$ over $F$ mapped by `emb` into the Lie algebra over $K$. It uses the torus morphism $i$, root datum $D$ and finite set $R$ of characters. Each $w$ must admit a decomposition $\mathrm{emb}(w)=\sum_{\alpha\in R}Y_\alpha$ into vectors of the corresponding weights, with scalars $z_\alpha\in K$ satisfying
$$
 [Y_\alpha,Y_{-\alpha}]=z_\alpha H_\alpha
$$
for each indexed root in $R$. For **every** such decomposition and choice of scalars it requires
$$
 2\,\mathrm{algebraMap}_{F,K}(Q(w))=\sum_{\alpha\in R}z_\alpha.
$$
For a set of roots closed under negation the factor two accounts for summing over both signs. Interchanging the weights negates both bracket and coroot. The predicate leaves root datum compatibility, closure of the set, characteristic, and linearity and injectivity of the map to the applications. It makes sense on rational subspaces as well as on the full root sum.
