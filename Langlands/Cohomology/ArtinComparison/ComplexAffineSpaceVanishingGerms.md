# Vanishing germs and polynomial ideals on complex affine space

The complex points of a polynomial quotient identify with the simultaneous
zeros of its ideal by evaluating the coordinate variables. A nonzero
element of a finite-type complex domain has dense nonvanishing locus on
complex points. Indeed, Noether normalization gives an open finite
projection on complex points. The constant coefficient of the element's
minimal polynomial is a nonzero polynomial on the base, and the preimage
of its dense nonvanishing locus is contained in the desired locus.

The analytic Nullstellensatz in Serre's *Géométrie algébrique et géométrie
analytique*, n° 6, Proposition 4, expresses a vanishing holomorphic germ
using regular functions vanishing on the closed subscheme.
`exists_polynomial_expression_of_vanishing_germ` applies this result to a
prime polynomial quotient at a point of its zero locus. Expressing each
regular function locally as a polynomial fraction gives a numerator
vanishing on the quotient near the given point. Density forces the
numerator to be zero in the quotient ring. The denominator is nonzero
at the point and its inverse is absorbed into the holomorphic coefficient.
