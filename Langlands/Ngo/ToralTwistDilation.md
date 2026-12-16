# Dilation of the twisted cover

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111**
(2010), §1.1, p. 9, equips the Cartan and the quotient with compatible scalar
actions. This module describes their descent through the outer twist of
§1.3.3, p. 11. The weight uses the product over all roots in §1.10, p. 20.

`EtaleRightTorsor.hom_ext` proves that two morphisms over the base are equal
if they agree after precomposition by any test carrying a frame. Pull back a
trivializing étale cover to the source. The disjoint union of its members
maps to the source by a flat surjection, hence an epimorphism. On each member
the original frame restricts to a frame, giving equality there. This proves
uniqueness for `IsTwistOf`. Applying the same test to action morphisms on a
product proves `TwistedSpace.action_ext`.

For a toral twist $A$ over $S$ and a split pair of scalar actions $δ$,
`A.Dilation δ` consists of actions of $\mathbb G_{m,S}$ on both twisted
schemes with the prescribed chart formulas and discriminant weight. In
`relativeAct`, a test over $S$ is viewed as a test over the coefficient ring.
The slice adjunction identifies points and `Gm.pointsEquiv` transfers the
same global unit. This transfers the split equivariance equation as well.
`value` pulls the line coordinate back along the twisted discriminant on any
test, and `preimage_regular` identifies the resulting basic open.

The module proves that `A.Dilation δ` is a subsingleton by comparing actions
in every chart. Given such a dilation, `Dilation.equivariant` proves the
cover is equivariant by reducing to the split equation on framed tests.
`Dilation.regular` proves invariance of the regular open, since multiplying
the discriminant by the given power of a unit leaves its basic open unchanged.
`ToralTwistDilationStatement` asserts existence for a given $A$ and $δ$ over
any commutative ring. This existence assertion is left open here.
