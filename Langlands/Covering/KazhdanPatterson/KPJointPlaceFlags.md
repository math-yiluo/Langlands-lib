# Local matrix coordinates for the simple-root height

For any place $v$, `abelPlaceMatrix` reads an adelic group point as a
matrix in $\mathrm{GL}_2(F_v)$. The map `abelSingleMatrix` inserts a matrix
at $v$ with identity at all other places. Both are continuous group
homomorphisms built using `localGLHomeomorph`. Their composite in this order
is `placePart`. In particular `abelPlaceHeight`, the global `splitHeight`
applied to the inserted matrix, recovers `placeCutoffCoordinate` on the
projection of an adelic point.

Write $Z$ for this height and $\ell$ for `abelPlaceLog`, the logarithm of
the idelic norm after inserting a single local unit. The two transformation
laws are

$$
 Z\left(\begin{pmatrix}1&t\\0&1\end{pmatrix}g\right)=Z(g),\qquad
 Z(\operatorname{diag}(u_0,u_1)g)
 =\tfrac12(\ell(u_0)-\ell(u_1))+Z(g).
$$

These are the local versions of `splitHeight_shear` and
`cutoffCoordinate_diagonal`. To apply them, the proof uses naturality of
`affinePointsEquiv` to read the projection entry by entry. A local upper
shear then inserts as an adelic upper shear with zero parameters away from
$v$, and a diagonal inserts as the diagonal of the two idèles obtained by
`abelPlaceIdele`. Equality in both cases follows by projecting at every
place. The same entry formula gives `abelPlaceMatrix_swap` for the rational
Weyl element. Finally the logarithm changes sign under inversion and is
unchanged by negating the unit, by the idelic product law for `splitLog`.
