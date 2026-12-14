# Restriction of embeddings to a completed factor

Let $K/F$ be an extension of number fields, $S$ a commutative $K$-algebra and $A$ a $K$-algebra. `PlaceTensor.CenterMap` is an algebra map from $F_v\otimes_F S$ to $F_v\otimes_F A$ over $F_v$ that preserves the given action of $K$.

For $w$ above $v$, projection in the place decomposition followed by scalar extension gives a $K_w$-algebra map from $K_w\otimes_K S$ to $K_w\otimes_K A$. Compatibility with the projection on the source is proved on pure tensors. Injectivity passes to this factor by lifting a putative kernel element to a tuple supported only at $w$.

Suppose $S$ is finite dimensional and generated over $K$ by $s$. If the map is injective and the image of $s$ in a matrix chart of positive size $n$ at one place has separable characteristic polynomial, `regular_degree` proves that $S$ has dimension $n$ over $K$. Indeed, all roots of the characteristic polynomial annihilate the minimal polynomial by spectral mapping. Separability gives equality of the two monic polynomials. The element $1\otimes s$ still generates the completed algebra, so the degree of the minimal polynomial gives its dimension. With this dimension known, `charpoly_eq` applies `charpoly_tmul_eq_map_minpoly` in any chart of size $n$ to identify the characteristic polynomial with the image of the global minimal polynomial.
