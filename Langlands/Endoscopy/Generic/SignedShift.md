# The opposite shift and the signed adjoint

`SignedShiftStatement` gives the full matrix calculations for the signed
twist in the compact test construction. It uses the shift calculation of
`SplitBC.Principal.power` and the adjacent-entry argument underlying
`SplitBC.SplitProjectionStatement`. Here the entries can lie in any field
extension $E/F$ and the adjoint uses any $F$-automorphism $\sigma$ of $E$.

In size $n+1$, `oppositeUnitShift` is the matrix $Z$ of ones on the first
subdiagonal with all other entries zero. Its $k$th power vanishes exactly
for $k\ge n+1$. The signed adjoint $S$ sends $Z$ to $-Z$, and
$\operatorname{tr}(ZX)$ is the sum of the first superdiagonal entries of
$X$. Applying the field trace to this identity gives the functional used
in `SignedDirectionsStatement`.

`strictUpperProjection` is the $F$-linear projection $P$ onto the strictly
upper entries. It is idempotent and commutes with $S$. Its kernel contains
the centralizer of $Z$, and the functional $X\mapsto\operatorname{tr}(ZX)$
vanishes on that kernel. With $[X,Y]=XY-YX$ one has
$$
\operatorname{tr}(Z[PX,Y])=\operatorname{tr}(Z[X,Y-PY]).
$$
The identity provides the two complementary directions for the alternating
form in `ExponentialFiltrationStatement` before restriction to eigenspaces.
