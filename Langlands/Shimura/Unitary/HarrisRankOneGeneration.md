# Finite generation for the Harris matrix pair

The map `harrisWittLie` conjugates a matrix from Witt coordinates to
signature coordinates and inserts it at the distinguished place. The
similitude coordinate and all other matrix coordinates are zero. The
image of the positive Witt subalgebra gives `harrisWittPositive`. The
Witt Iwasawa sum extends to the full Harris Lie algebra using
`harrisKAlgebra`, the complexified Lie algebra of the full stabilizer.
Its signature commutation condition uses only the distinguished matrix
coordinate, so it contains the similitude coordinate and the other
matrix factors.

The image of the distinguished matrix trace Casimir is central in the
full enveloping algebra. To check this, split a Harris Lie generator
into its distinguished component and an element with zero distinguished
coordinate. The first term commutes with the trace Casimir by matrix
centrality. The second commutes with the full distinguished factor.
The map on enveloping algebras carries the Witt quadratic remainder
into the Harris quadratic remainder.

For matrix size `r + 2` and a finite set of places, local finiteness of
the stabilizer action makes the orbit span of a nonzero vector
finite-dimensional. Stabilizer tangents span `harrisKAlgebra`, and a
functional annihilating the orbit span gives zero derivative along
each tangent. This proves stability under `harrisKAlgebra`. When the
Lie action is irreducible, the orbit span generates under the Lie
action. Under a scalar action of the distinguished trace Casimir,
the transported quadratic relation gives finite generation over the
enveloping algebra of `harrisWittPositive`.
