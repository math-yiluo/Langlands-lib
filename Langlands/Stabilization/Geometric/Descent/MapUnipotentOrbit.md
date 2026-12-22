# Mapping the representative of a unipotent orbit

In the setting of Arthur, *A stable trace formula I*, §1, pp. 15–19, and
*A stable trace formula II*, §1, p. 16, consider a homomorphism $f$ over
the number field from one component group scheme to another. Given a
bounded rational section unipotent globally and at the places in $S$,
`RationalOrbit.unipotentImage` constructs the rational orbit of its image
with any central character on the target.

`ComponentLocalization.mapHom` changes the base of $f$ and uses the
chosen local isomorphisms on both sides. Naturality of scalar extension
shows that evaluation commutes with localization. At each place outside
$S$ the local homomorphism is continuous for the point topologies, so the
image of a witnessing compact subgroup witnesses boundedness in the
target. At the places of $S$ use `Component.Unipotent.map`, which tests
unipotence by restriction of representations, just as over the number
field. This supplies the inputs of `RationalOrbit.ofUnipotent`.

The construction only takes the image of the specified point. It makes
no assertion about transporting orbital measures or distributions along
an arbitrary homomorphism.
