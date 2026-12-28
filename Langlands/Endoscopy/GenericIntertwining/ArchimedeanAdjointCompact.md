# Bounded classical parameters and compact adjoint image

For `ClassicalAdjoint.Parameter` with quadratic component character and a
twist fitting the Levi, `constituentRead` embeds an adjoint weight space
into the matrix algebra. It restricts `adjointRead` to the weight fibre.
`constituentRead_injective` follows from the injectivity on the whole
adjoint representation and the subtype inclusion.

Assume the closure of the parameter values in the general linear group is
compact, as in `Parameter.Bounded`. For a fixed matrix $X$, the adjoint
orbit lies in the union of two compact images of this closure. The two
maps conjugate $X$ and its image under `twistLie` respectively. Both maps
are continuous because the matrix and inverse matrix are continuous on
the general linear group. Thus the closure of the orbit is compact.

The proof of `constituent_compact` uses a finite-dimensional observation.
Read the images of a basis under an endomorphism in an ambient space via
an injective linear map. These coordinates determine the endomorphism,
so this coordinate map has a linear left inverse. Both maps are continuous
for the module topologies. The coordinates of the representation operators
lie in the product of the compact orbit closures for the basis vectors.
The image of this product under the left inverse is compact and contains
all the operators, hence also their closure. This argument includes the
zero weight space and spaces of dimension zero.

`Parameter.toClassical_compact` applies this to every weight representation
in `Parameter.toClassical`, with its standard Levi and initial positive set
hypotheses. The element used for triangularization can be arbitrary.
