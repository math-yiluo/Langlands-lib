# Values of the upper root map

`upperParameter t` divides the upper right matrix entry by the image of
the scaling unit \(t\). Over an algebraically closed extension,
`UpperRootCoordinates.upperParameter_leftInverse` proves that it recovers
the original parameter on the upper root subgroup. In particular this
parametrization is injective on geometric points.

In the splitting used by Langlands–Shelstad, *On the definition of transfer
factors*, §§2.1 and 2.3, the rationality condition for the normalized
root maps involves all parameters. Here `UpperRootCoordinates.upper_apply`
deduces all upper root values over an algebraically closed extension \(K/F\)
from the value at \(1\) and the diagonal coroot. In the given point
representation \(M\), the resulting formula is
\[
 M(x(c))=\begin{pmatrix}1 & ct\\0 & 1\end{pmatrix},\qquad t\in F^\times .
\]

`pinnedCorootPoint_eq` identifies the coroot evaluation with the one using
the identity test scheme, by naturality of the units coordinate.
`charValue_pinnedCorootPoint` uses the pairing of a root with its own
coroot to get the square of that coordinate. Equivariance now expresses
\(x(v^2)\) as the diagonal conjugate of \(x(1)\), giving the matrix by
multiplication. Every nonzero parameter admits such a unit square root.
The zero parameter maps to the identity.

`UpperRootCoordinates.rootPoint_smul` assumes also characteristic zero
for \(K\), injectivity of \(M\) and its compatibility with coefficient
conjugation. By `IsNormalizedRootHom.unique`, any two root maps
normalized at this same simple root coincide with the one in the
coordinates. Entrywise conjugation preserves \(t\), so the two resulting
points satisfy \(\sigma(x(c))=y(\sigma(c))\). This argument concerns the
chosen simple root. Stability of the base under Galois is a separate condition.
