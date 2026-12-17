# Detecting neutral reduction on a branch

`Langlands.Ngo.Local.WeilReductionStatement` concerns a finite $R$-algebra $B$, an algebraically closed $R$-field $K$ and a lattice $X$. A finite group $W$ of order invertible in $K$ acts on $B$ and $X$. The $R$-algebra maps $B\to K$ form a single orbit, and the stabilizer of a chosen $p:B\to K$ is the image of $\pi:I\to W$. Let $\alpha$ denote the resulting action of $I$ on $X$.

Let $G$ be a smooth affine group scheme over $R$ with a specified natural isomorphism of its affine point functor with the fixed Weil functor of these actions. A section $x\in G(R)$ corresponds to an equivariant character $q$. Reduce $q$ along $R\to K$ and evaluate it at $p$ using `neronEvaluation`. This gives a point of the torus fixed subgroup defined by $\alpha$. The proposition asserts that `reductionComponent K G x` is trivial exactly when this point belongs to the connected component of the identity in that fixed subgroup.

This is the special fibre comparison needed for the normalized cameral model in Ngô §3.9.3. The formulation isolates the geometric argument over a general base ring. It neither assumes a connected fixed subgroup nor requires the finite algebra to have reduced fibres.
