# Coordinates of toral tangents in a square of fields

Let $T$ be a commutative group scheme over a field $F$ and $K/F$ a field
extension. For a tangent vector $t$ of $T$ with coefficients in $K$ and a
character $\chi$ of $T_K$, `toralCoordinate` is the coefficient of
$\epsilon$ in the value of $\chi$ on the corresponding point of
$T_K(K[\epsilon]/\epsilon^2)$. This extends `StableToralClassProof.coord`
to characters defined over the coefficient field.

* `toralCoordinate.ext` says that these coordinates determine $t$ if
  $T_K$ is a split torus. It uses injectivity of `coord` and the equivalence
  of tangent kernels under base change.
* `toralCoordinate.target` moves a homomorphism of commutative group
  schemes over $F$ from the vector to the character, by composition after
  base change. The proof uses naturality of the equivalence on affine points.
* `toralCoordinate.tower` concerns two towers $F\to E\to L$ and
  $F\to K\to L$ with the same composite. Regard the scalar extension of $t$
  to $L$ as a vector on $T_E$ with coefficients in $L$. Transport $\chi$
  from $T_K$ to $(T_E)_L$ via the tower isomorphisms. The new coordinate is
  the image in $L$ of the old coordinate in $K$.

For the last assertion first compare affine points. Both iterated base
changes project to $T$, and the two projections agree after transport by
the tower isomorphisms. This follows from the first projection formula for
each pullback comparison. The equivalences on affine points implement
these projections on the underlying scheme maps. Consequently character
evaluation agrees on the two sides by functoriality and the base change
formula for characters. Apply this to the dual numbers over $L$ and use
naturality for the coefficient map from the dual numbers over $K$. Taking
the second component gives the stated formula.
