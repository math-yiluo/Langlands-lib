# Rational representatives inside geometric Lie classes

Let $K/k$ be a Galois extension and $G$ an affine group of locally finite type over $k$ with countable rational Lie algebra. For $X\in\mathfrak g(k)$ write $C_K(X)$ for the rational points whose extensions are conjugate to $X_K$ under $G(K)$. This is `LieKernel.stable G K X`. Over a number field one may take $K=\bar k$.

For any subset $P$ of the rational Lie algebra, `StableClassesStatement` gives a countable family $r_i\in P$ meeting each $C_K(X)$ for $X\in P$ exactly once. The predicate `StableBases` expresses this property.

For any such family, use `LieClasses K (r i)` for the rational classes of the fixed geometric orbit of $(r_i)_K$, as defined by `StableOrbit.RationalClasses`. The function `classVector` takes a class to the rational endpoint of its chosen transporter. These endpoints belong to $C_K(r_i)$ and cover every rational orbit in $C_K(r_i)$, even one disjoint from $P$. Two endpoints related by $G(k)$ have the same pair of indices.

This is the representative construction for the two levels of conjugacy in J.-L. Waldspurger, *Le lemme fondamental implique le transfert* (1997), §10.9, p. 224. Here the base and the endpoints are in the Lie algebra of the same group. The construction does not compare inner forms.
