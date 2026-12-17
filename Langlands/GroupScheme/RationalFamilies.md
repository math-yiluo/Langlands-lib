# Detecting the identity component by integral families

Let $G$ be a smooth affine group scheme over a field $K$. Present its affine point functor by a natural isomorphism with a group-valued functor $F$ on commutative $K$-algebras. Call a group homomorphism $\varphi$ from $F(K)$ constant in integral families if, for every domain $A$ over $K$, every $y\in F(A)$ and every pair of $K$-algebra maps $f,g:A\to K$, the two values $\varphi(F(f)y)$ and $\varphi(F(g)y)$ agree.

`Langlands.GroupScheme.RationalFamiliesStatement` says that $x\in G(K)$ has trivial image under `rationalComponentProjection` if and only if every such homomorphism sends the image of $x$ in $F(K)$ to the identity. Both the test algebras and the target groups are taken in the universe of $K$.

This criterion is derived from the geometry of the identity component. It lets one compute the neutral subgroup in the special fibre calculation of Ngô §3.9.3 using a functor of equivariant characters. It requires no algebraic closure assumption on $K$.
