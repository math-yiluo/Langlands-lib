# A common normalization for the integral and the input

Suppose the permuted block shape equals the original one. For two
Levi tuples $X,Y$, `IsReorderedLevi` means that $X_{w^{-1}i}=Y_i$
for each $i$. Heterogeneous equality compares matrices whose sizes
are indexed by different blocks.

`exists_normalizedCompact` applies to a scalar function whose transport
to the adelic group belongs to `datumAutomorphicSpace`. For every point
$p$ there are a compact point $k$, a source Levi point with tuple $X$,
a target tuple $Y$ as above and a nonzero scalar $c$ such that

* $c\varphi(p)$ is the normalized slice of $\varphi$ at $k$ and $Y$.
* For every parameter $s$, $c M(w,s)\varphi(p)$ equals the integral
  at $k$ with the input left translated by the source Levi point,
  multiplied by the inverse half character at $X$.

The proof uses the radical, Levi and compact decomposition in the
target parabolic. The scalar is the inverse half modulus of its Levi
factor. For the first identity, invariance removes the radical and
`datumHalfModulus` converts the scalar to matrix coordinates. For
the second, `intertwiningOperator_leftInvariant` removes the radical
and `intertwiningOperator_levi_mul` transfers the normalized translation
to the source side. The equality of the shapes lets us read the target
slice in the original coordinates. The formula for the reordered
entries follows from `leviPointsHom_datumBlockConjugation`.
