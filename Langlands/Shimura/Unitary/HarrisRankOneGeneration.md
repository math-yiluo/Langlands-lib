# Finite generation for the Harris matrix pair

The map `harrisWittLie` conjugates a matrix from Witt coordinates to
signature coordinates and inserts it at the distinguished place. The
similitude coordinate and all other matrix coordinates are zero. The
image of the positive Witt subalgebra gives `harrisWittPositive`. The
Witt Iwasawa sum extends to the full Harris Lie algebra because the
similitude coordinate and the other matrix factors lie in the compact
Lie subalgebra.

The image of the distinguished matrix trace Casimir is central in the
full enveloping algebra. To check this, split a Harris Lie generator
into its distinguished component and an element with zero distinguished
coordinate. The first term commutes with the trace Casimir by matrix
centrality. The second commutes with the full distinguished factor.
The map on enveloping algebras carries the Witt quadratic remainder
into the Harris quadratic remainder.

In an irreducible module of the Harris matrix pair, the orbit of a
nonzero vector spans a finite-dimensional generating space. It is
stable under the compact Lie algebra because tangents span that algebra
and each coefficient in the annihilator of the space has zero derivative
along the compact action. Under a scalar action of the distinguished
trace Casimir, the transported quadratic relation then gives finite
generation over the enveloping algebra of `harrisWittPositive`.
