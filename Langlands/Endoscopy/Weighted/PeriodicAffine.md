# Periodic integral points of an affine group scheme

Let $G$ be an affine group scheme over the integers of a nonarchimedean
local field $K$. Write $A$ for the integers of the maximal unramified
extension and $B$ for their completion. The cohomological vanishing used
in Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4, p. 155
requires points over $A$. To relate them to the completed Lang equation,
`completionPointsEquiv` identifies $G(A)$ under the canonical inclusion
with the subgroup of $G(B)$ periodic under arithmetic Frobenius, assuming
$G$ locally of finite type.

The proof uses [affine coordinates](../../GroupScheme/Lie/AffineCoordinates.md).
An injective coefficient map is injective on points. A point descends if
its coordinate homomorphism takes values in the image, by restricting the
codomain and then composing with the inverse from that image.

`frobenius_coordinates` checks by induction that powers of Frobenius act
coordinatewise. For any periodic point, each coordinate comes from $A$
by the [fixed integer comparison](PeriodicIntegers.md). This gives
`descend_periodic` without any finite type assumption. Conversely, for a
point over $A$, choose finitely many generators of the coordinate algebra.
The images of the generators in $B$ are individually periodic, so one can
multiply their periods to obtain a common positive period. The two
coordinate homomorphisms then agree on generators and hence everywhere.
This proves `completion_periodic` and gives the claimed group isomorphism.
