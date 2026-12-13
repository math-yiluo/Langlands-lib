# Geometric intertwining on similitude points

Let $S$ be a commutative finite-dimensional algebra over a field $K$ extending the totally real ground field $k$. Let $T$ be identified over $k$ with $\Omega\otimes_K S$ for an algebraically closed extension $\Omega/K$. The map $S\to T$ is required to correspond to $a\mapsto 1\otimes a$.

`similitudeAmbientExtension` reassociates the scalar extensions of the ambient algebra $B$ and applies this identification. Its formula on $1\otimes x$ follows by tensor induction.

`exists_geometricIntertwiner_iff` gives a simultaneous criterion for two families of similitudes over $S$. A single similitude over $T$ intertwines their images if and only if corresponding multipliers agree over $S$ and one unit of $S\otimes_k B$ intertwines all underlying units. The index type is arbitrary.

This criterion combines two algebraic arguments. In the forward direction, injectivity on coefficients gives equality of the multipliers by cancellation. The ambient equivalence transports the intertwiner to the scalar extension of the finite-dimensional $K$-algebra $S\otimes_k B$. Apply `exists_simultaneous_intertwiner` to descend it. Conversely, extend the ambient unit to $T$ and use `geometricSimilitudeExchange` with the map from $\Omega$ to $T$. The inverse-adjoint correction preserves every intertwining relation by equality of the multipliers.
