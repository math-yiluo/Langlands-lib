# Haar pushforward for the division Weyl map

`DivisionWeylTorusMatch.divisionWeylMeasure` uses the same regular torus
parameters and discriminant weight as the split Weyl map. The measure on
the division torus is the image of the split torus Haar measure under the
centralizer isomorphism.

The Haar measure on `Dˣ` is regular because `Dˣ` is second countable and
locally compact, so `divisionUnits_haar_rightInvariant` of
`DivisionUnitCompactQuotient` makes it right invariant, as the quotient
measures require. The generic local Weyl chart applies near each
division-side orbit point.
The division adjoint defect gives the same determinant as the ordinary
split defect there. The local pushforward scales Haar measure by the inverse
absolute determinant. On a smaller chart this scale is constant, and the
discriminant density cancels it. The product-measure identities transfer
these chart statements to the shared parameter space.

The orbit map has open image because it is locally an open embedding.
A countable cover by those local embeddings gives the global pushforward
on its image, with multiplicity the common rational Weyl order. This is the
division-side measure term in the elliptic Weyl comparison of Badulescu
2002, §6, pp. 745–746.
