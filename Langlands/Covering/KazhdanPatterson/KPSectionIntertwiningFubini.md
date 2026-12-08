# Fubini for the Eisenstein section average

`kpSectionIntertwiningIntegrand` evaluates the section-average integrand at
an element of a Weyl intertwining orbit. The two variables are the torus
coset and the coordinates of the upper unipotent orbit. The construction
combines the section laws and torus average on pp. 108–109 of Kazhdan and
Patterson, *Metaplectic forms* (1984), §II.1, with the Weyl integral
and its transfer to the starred model in Proposition II.1.2 on p. 110.

For commutative `H`, the matching left transformation law on `S ∩ H`
makes the weighted translate independent of the representative. This
allows the averaging integrand with the common left character to descend
to `H / (S ∩ H)`. Continuity of the section and the inducing factor
gives continuity by descent along the open quotient map. A continuous
compatible lift then gives continuity in the Weyl coordinates.

The product-integrability result assumes compact averaging and additive
adelic quotients, a finite measure on the averaging quotient, and a
covolume-one additive adelic Haar measure in the Weyl coordinates. It also
assumes a spherical bound of exponent `l + ρ` with `lᵢ − lᵢ₊₁ > 1`.
For each coset, choose a representative where the norm of the inverse
inducing factor times the spherical weight is uniformly bounded. A single
bound suffices because the images of strict sublevel sets form a directed
open cover of the compact averaging quotient. The left transformation
law of the Iwasawa weight then gives an integrable majorant on the
product. The integral exchange uses product integrability, a finite
averaging measure, and a σ-finite additive measure.
