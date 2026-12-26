# Detecting equality at a finite set of places

For the direct images in Kaletha, *Global rigid inner forms*, §3.7,
pp. 44–46, this module derives injectivity from the stabilizer condition
3.3.1(3) on p. 26. The derivation works in the ambient quotient of all
divisors by the cocharacter relations.

For a base map $b:V\to V'$ a `PlaceSystem.Projection` is an equivariant
map of positions $p:X'\to X$ sending the chosen position above $b(v)$
to the one above $v$. `ofStabilizers` constructs it from assigned values
$a(v')$ on the chosen positions. Each $a(v')$ must be fixed by the
stabilizer of the chosen position over $v'$. Then translation of the
assigned value is independent of the translating element, which proves
equivariance for the map defined using the normalized representatives.
It follows that $p$ is a left inverse to `PlaceSystem.lift`.

For `Index.placeProjection`, keep the prescribed finite lift over each
place in $S$. At a place outside $S$, take the image of the distinguished
absolute position in the finite orbit there. `RealizesStabilizers`
provides a position above some place **in** $S$ with that same finite
stabilizer. This position is fixed by the original decomposition group,
so it can serve as the assigned value. It need not be distinguished.

Equivariance carries the relations into the finite relations. Thus
`Projection.ambient` takes classes of arbitrary divisors to finite
classes. Its composite with the transition on the plus group is the
inclusion in the ambient quotient, by composition of direct images.
Consequently `Index.toAbsolute_injective` holds at a level that realizes
stabilizers and splits the coefficients. Compatibility with refinement
then gives `Index.transition_injective` under the same assumptions on
the starting level.
