# Rational parabolics and local vertices

Halleck-Dubé, §16.1, p. 150 defines the local height using $F$-rational characters and takes the hull over all $F$-parabolics with the given Levi. The following construction allows arbitrary linear projections and additive Haar measures. In the local weight the projection is the one to $\mathfrak a_M^G$.

## The height

Fix a nonarchimedean local field $F$, an integral model $B$ of $G$ and an embedding $i:M\to G$. Put $K=B(\mathcal O_F)$. A `LocalParabolic` displays a rational parabolic $P\to G$ and a rational Levi $M\to P$ whose composite is $i$, with $P(F)K=G(F)$. The constructor `ofCocharacter` derives the covering for connected reductive generic and special fibres when an integral cocharacter cuts out the parabolic on the generic fibre.

Take a retraction $r:P\to M$ from the Levi decomposition. For $g=pk$ with $k\in K$, the height is
$$
H_P(g)(\lambda)=-\operatorname{val}_F(\lambda(r(p))).
$$
For any two such factorizations, the ratio of the parabolic factors belongs to the preimage of $K$ in $P(F)$. This subgroup is compact by closed immersion, so all rational characters of $P$ have valuation zero on it. Applying this to $\lambda\circ r$ proves `height_eq`. The section identity gives `height_mul`, which says $H_P(i(m)g)=H_M(m)+H_P(g)$.

## Descent and volume

`LocalParabolics` lists each parabolic image exactly once as a subgroup functor. For a linear map $\pi$ out of $\operatorname{Hom}(X_F^*(M),\mathbb R)$, set $y_P(g)=\pi(-H_P(g))$. All $y_P$ acquire the same translation on left multiplication by $M(F)$. Given $H\subset i(M(F))$, `vertices` therefore descends $y_P-y_{P_0}$ to $H\backslash G(F)$ using the first listed parabolic $P_0$. The intended $H$ is the stabilizer in a Lie orbital integral. `weight_vertices` applies `weightTransport` with identity linear map and unit scale to prove that the volume of the hull on the quotient is precisely the original volume.

`LocalVerticesStatement` is the internal assertion that, for connected reductive $G$ and an embedded rational Levi, the coverings for all these parabolics suffice to give such a list, and all lists give the same volume on each quotient. The assertion includes changes of parabolic presentations and of the reference parabolic.
