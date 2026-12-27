# Central sections over a geometric field

Let $G$ be split pinned over $k$ in good characteristic, with its adjoint action, characteristic map and Kostant section. Fix an identification of its root datum with the underlying root datum of $D$. Write $X$ for the character lattice of $D$ and $Q$ for the root span. Let $K$ be an algebraically closed extension of $k$.

`GeometricArcCentreStatement` takes a map $a$ from $\operatorname{Spec} R$ to the split characteristic base and a map $u$ to $\operatorname{Spec} K$ through which the structure map to $\operatorname{Spec} k$ factors. A specified map $R\to K$ gives a section of $u$. Assume the pullback $H$ of the Kostant centralizer along $a$ is smooth and affine over $R$.

The statement gives sections of $H$ indexed by the characters of $X/Q$ with values in $K^\times$. Their reductions meet every component of the fibre at the specified $K$-point. In the ambient group each section is the pullback along $u$ of a central torus point. Its values on the original characters are given by the weight isomorphism followed by projection to $X/Q$ and the indexing character.

This is a derived step for the geometric component comparison in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 4.10.3, pp. 72–73, and §5.5, p. 98. On a geometric disc one takes $R=K[[t]]$ and reduces by the constant coefficient. The pinning remains over the initial field and the root datum identification permits using the same lattice as in a chosen frame of the cameral cover. The statement concerns the ambient projection of each section. Evaluating it in a twisted cameral chart is a separate comparison.
