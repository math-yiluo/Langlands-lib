# Power bounds at the added places

J. Arthur, *A stable trace formula I. General expansions*, §2,
pp. 30–31, uses bounded classes modulo the central torus in the
description of the projection of the discrete elliptic set. For a
rational representative, `GlobalKGroup.BoundedOutside` asks for
membership in a compact subgroup at each omitted place. This module
gives a sufficient condition to pass from one bound to the other.

`fullOrbit_eq_of_mem` changes the representative of a class for
unrestricted conjugators by composing a central translation and a
conjugation, and then using their inverses. `IsBoundedModulo.of_orbit`
transports the compact set by conjugation and absorbs the powers of
the central translation into the correcting central elements.
Consequently `isBoundedModulo_of_mem` applies to every member of a
bounded class, although the definition requires only one witness.

`CompactImages` requires compactness of the image of the central
points for every component tuple at the added places. This holds
for finite central point sets, in particular trivial ones. It also
follows from compact local images since the image on a tuple is
the product of the local images. Under this hypothesis
`CompactImages.powers` multiplies the compact set for the corrected
powers by the inverse of the compact central image. This bounds all
integer powers of the element itself.

`CompactImages.boundedOutside` applies this argument to a rational
element bounded outside the enlarged set and bounded modulo the
central torus on the difference. Each coordinate projection gives
a compact set containing all the local powers. The compact subgroup
criterion `Component.isBoundedPoint_iff` then gives boundedness
outside the original set. Compactness of the central images is an
extra hypothesis in this last implication.
