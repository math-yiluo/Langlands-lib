# Gluing maps by testing on points

For schemes $U,X,Y$ over $S$, a `LocalMap U X Y` assigns to each pair
$a:T\to U$ and $x:T\to X$ a point of $Y(T)$, naturally under change of
$T$. Evaluating on the projections of $X\times_S U$ yields `LocalMap.hom`.
Naturality recovers the operation by precomposition with $(x,a)$. The
condition `Realizes` says that a global map $X\to Y$ induces this operation.
By evaluation on the projections it suffices to check one triangle.

Suppose that `AffineArrows i j` holds for $U\leftarrow K\rightarrow D$,
that $X$ is flat affine over $S$, and that $Y$ is affine over $S$.
`LocalMap.glue` gives a unique map realizing operations on $U$ and $D$
that agree on every test over $K$. The proof uses the preceding triangles
and the Cartesian squares for $X\times_S K\to X\times_S U$ and
$X\times_S K\to X\times_S D$. These squares follow by cancellation from
the pullback squares defining the products. Applying uniqueness to the
operations of a global map yields `AffineArrows.ext`.

When $Y$ is also flat over $S$, `AffineArrows.isIso` tests invertibility of
a map $X\to Y$ by unique solvability of the inverse problem on points over
either piece. Uniqueness gives both naturality of each local inverse and
agreement on the overlap. Gluing gives a map $Y\to X$ and the two inverse
laws reduce to the local ones by `AffineArrows.ext`. This uses only the
stated arrow gluing property. The projections of a product in the slice
also give `affine_tensor` and `flat_tensor` by base change and composition.
