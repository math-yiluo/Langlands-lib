# Weyl integrals over one matching torus

`DivisionWeylTorusMatch.integral_eq_on_orbitImages` chooses compatible quotient
measures on both sides, with the division-side torus Haar measure transported
from the split torus. At every regular parameter, both fixed tori are the
actual centralizers. The transported torus measures are associated at that
point because the isomorphism sends its split element to its division match.
`MatchAt` then equates the two inner orbital integrals.

The two weighted Weyl measures use the same torus parameter space and
discriminant. Fubini gives equal integrals there, and the pushforward
identities express them as the respective Haar integrals over the open
orbit images times their common positive Weyl order. Cancelling this order
gives the result. The proof applies the elliptic torus comparison of
Badulescu 2002, §6, pp. 745–746 to the Haar integrals.
