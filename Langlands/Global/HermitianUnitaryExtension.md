# Extension of isometries of Hermitian triples

`framePairLinear` expresses the Hermitian pairing as a bilinear map over the
fixed scalar ring. Two applications of basis extensionality show that testing
on pairs of basis vectors suffices for membership in `frameUnitary`. When the
line coefficient is a unit, pairing against the three coordinate vectors
separates triples. Applying this observation after transporting the test
vector through an isometry proves `frameUnitary_right`, compatibility with
right multiplication by any algebra element.

For a finite dimensional rational algebra and a commutative rational
coefficient algebra $R$, `extendedFrameUnitary` is the group for the
base-changed involution and coefficient. `extendFrameEquiv` transports the
tensor extension of an automorphism through `frameTensorEquiv`.
`extendFrameUnitary` restricts this construction to isometries by testing
on `extendedFrameBasis` and using `framePair_extension`. The same basis
checks the homomorphism identities. The product of these maps for the reals
and the finite adeles defines `frameUnitaryDiagonal`. Injectivity follows
by evaluating both components on extended rational triples and applying
`frameDiagonal_injective`. These constructions are internal consequences of
the scalar extension identities for the pairing and coordinates.
