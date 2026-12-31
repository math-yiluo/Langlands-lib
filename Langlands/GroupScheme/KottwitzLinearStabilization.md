# Linear stabilization by binary norms

`KottwitzHilbert.LinearStabilization k f g` is an algebraic variant of
`NormStabilization`. It allows different source spaces for the two
functions and ends with a linear isometry. In each step, for a finite
field extension $E/K$ and surjective linear functional $l:E\to K$, add
$l(x^2-dy^2)$ to the first function and $l(t(x^2-dy^2))$ to the second.
The multiplier $t$ must lie outside the values of the binary form over
$E$. The index $k$ counts steps. The definition `extendForm` records
one such addition with a specified multiplier.

This variant allows one to follow the operations in `TraceDecomposition`
before choosing topologies. The proofs proceed by induction on the
stabilization.

* `reparam` extends changes of coordinates by the identity on each
  added pair of variables and conjugates the final isometry by the two
  changes of coordinates.
* `sum` first treats an isometric first summand by induction on the
  second comparison, reassociating products at each step. Induction on
  the first comparison then moves its next pair of variables past the
  second summand. The equality of the functions uses commutation of the
  two last terms of a sum. This adds the lengths.
* `transfer` restricts the final isometry to the ground field. At a step
  over a tower $K\subset L\subset E$ the extension $E/K$ is finite.
  Compose the restricted functional $E\to L$ with $L\to K$. The composite
  remains surjective, and additivity distributes the transfer over each
  adjoined summand. The assertion about represented values stays over $E$.
