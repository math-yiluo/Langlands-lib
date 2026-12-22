# Restricting an embedded connected discrete series

Suppose that an open group embedding $f:H\to G$ is compatible with the
maps to the units of the same real algebra, and the two reductive
realizations use the same dagger. `HasSeriesVector.pullbackAlong` says that
restriction along $f$ preserves `HasSeriesVector` at the same ambient vector
$x$. This is a transport lemma for the discrete series occurring inside
the inducing coefficient in `CayleySeriesVector`.

`openEmbeddingComponentEquiv` is the continuous group isomorphism
$H^\circ\to G^\circ$ induced by $f$. Its image is connected and contains
the identity. It is also an open subgroup, hence closed, so it contains
$G^\circ$. The embedding property gives continuity of the inverse.

For a continuous group isomorphism identifying the two linear realizations,
`corootVector_toUnitsEquiv` transports the vector dual to the imaginary
part of a form on a Cartan subalgebra. The transported vector satisfies
the defining negative trace pairing on each transported Cartan element.
Surjectivity and uniqueness then identify it.

Apply `isDiscreteSeriesOfParameter_toUnitsEquiv` to the inverse of the
component isomorphism. This carries the parameter, Haar measure and
discrete series to $H^\circ$. The vector calculation identifies their
ambient vector with $x$. The original isometric inclusion still intertwines
the actions after restriction.
