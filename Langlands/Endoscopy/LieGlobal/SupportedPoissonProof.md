# Constructing the two supported orbital sums

First take the quotient of the rational Lie vectors by rational conjugacy. The vectors form a countable type by finite coordinates over the number field. In `exists_contributing_representatives` restrict the quotient to classes possessing a vector with a nonzero conjugate value. Choose such a vector in each class. The equations for their images in the quotient give disjointness and coverage via `Quotient.sound` and `Quotient.exact`.

`HasEllipticProjection.elliptic` applies `ellipticDescent` using the inverse canonical Lie equivalence for the base change. This yields the spectral condition for convergence. Independently, a nonzero value of the integrand gives a projected conjugate with full torus centralizer. `HasEllipticProjection.toral` applies `toralDescent` to recover a torus centralizer over the number field.

In `supportedOrbitSum` the adelic stabilizers thus commute internally, so `lieOrbital` supplies compatible measures for each chosen class. The orbital expansion for these representatives and measures gives the sum, orbital integrability and finite stabilizer covolumes. Compatibility includes a nonzero measure on the principal quotient of the stabilizer. Its total mass therefore has positive real value by finiteness.

Finally `supportedPoisson` applies `orbitalPoisson` with the two spectral conditions and applies the construction separately to the two expansions. This gives the same theta integral on both sides as in the Poisson step of Waldspurger (1997), §10.11, p. 230.
