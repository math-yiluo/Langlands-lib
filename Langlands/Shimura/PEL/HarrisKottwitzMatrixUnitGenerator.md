# Cyclic vectors for products of matrix algebras

`matrixUnitGenerator` is an elementary linear algebra lemma for detecting a generator of a reduced lattice. Let $X$ be a finite-dimensional vector space over $k$ with a complete system of matrix units $e^s_{ij}$ for a finite collection of blocks of size $n>0$. Suppose that each $e^s_{00} X$ has dimension $n$. Then any family of operators whose linear span contains all the matrix units has a spanning orbit.

Choose a basis $b^s_j$ of each $e^s_{00}X$ and set
$$v=\sum_{s,j}e^s_{j0} b^s_j.$$
The matrix unit relations give $e^s_{ij}v=e^s_{i0}b^s_j$. These vectors lie in the span of the given orbit by linearity of evaluation at $v$. They span each diagonal summand since $e^s_{ii}x=e^s_{i0}(e^s_{0i}x)$ and the inner vector belongs to $e^s_{00}X$. Summing the diagonal projections gives all of $X$.

`splitGenerator` applies this argument to a representation of a finite product of matrix algebras and any family spanning that algebra over $k$. It verifies multiplication and completeness for `splitUnit`, the one-entry matrix supported on a single factor, and maps the spanning relation through the representation. The rank hypothesis on the corner in each factor remains explicit.
