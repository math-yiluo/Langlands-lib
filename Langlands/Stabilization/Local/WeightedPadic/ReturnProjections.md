# Simultaneous projections by interpolation

`ReturnProjections.resolve` is the finite-dimensional linear algebra used for `ReturnSplittingStatement`. Let $A_k$ be an arbitrary family of endomorphisms of a finite-dimensional complex normed space. Assume that simultaneous eigenfunctionals separate points, meaning that for every nonzero $x$ there is a functional $l$ with $l(x)\ne 0$ and $l A_k=b_l(k) l$ for every $k$.

These functionals span the dual, so a finite set of nonzero ones still spans it and detects equality. Form the finite set of distinct functions $b_l$ on the index set. To isolate $b$ from this set, for each other $a$ choose $k$ with $a(k)\ne b(k)$ and multiply by

$$
\frac{A_k-a(k)I}{b(k)-a(k)}.
$$

Induction on the set of other functions constructs the resulting endomorphism. It fixes the functionals with eigenvalues $b$ under precomposition and kills those with the other listed eigenvalues. Each step preserves commutation with every operator commuting with all the $A_k$.

Testing on the finite spanning set now gives all projection identities, the sum equal to the identity and the scalar action of each $A_k$ on each image. Each projection is nonzero because it fixes at least one nonzero functional. A finite reindexing puts the family in the form indexed by `Fin n`.
