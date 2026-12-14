# Weyl products in field coordinates

This linear algebra criterion specializes `SeparatedWeylProduct` to a product of vector spaces over finite separable extensions. It is designed for the torsion centralizers in Kazhdan–Patterson, *Towards a generalized Shimura correspondence* (1986), §5.

Let $E$ be algebraically closed over $F$ with absolute value $v$. Suppose an $F$-linear coordinate isomorphism identifies a regular semisimple matrix $g$ with the family of matrices $B_i$ acting on $L_i^{d_i}$, with each $L_i/F$ finite separable. Let $x$ generate $\prod_i L_i$ as an $F$-algebra. For each pair of embeddings $\sigma:L_i\to E$, $\tau:L_j\to E$ with $\sigma(x_i)\ne\tau(x_j)$, assume

$$v(1-a/b)=1$$

for all nonzero roots $a,b$ of the respective mapped characteristic polynomials. Then `scalarCoordinateWeyl` gives

$$v(D(g)) = v\left(\prod_i N_{L_i/F}(D(B_i))\right),$$

where both arguments of $v$ are mapped from $F$ to $E$ and $D$ denotes `weylDiscriminant`.

`embeddings_separated_by_generator` first shows that equality on $x$ forces two evaluation maps to agree on the whole product by polynomial evaluation. Testing single coordinates recovers both the index and the embedding. Thus the separation condition applies to all distinct pairs in the family indexed by a field and one of its embeddings. Its total dimension is the rank of $g$ by `AlgHom.card` and the dimension formula for the coordinate isomorphism. The surjection to each coordinate gives divisibility by `scalarCoordinateCharpoly`, which persists after mapping to $E$. Applying `separatedWeylProduct` and then `Algebra.norm_eq_prod_embeddings` gives the asserted equality.
