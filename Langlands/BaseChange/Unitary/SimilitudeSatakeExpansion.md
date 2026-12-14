# Satake values in the elementary trace expansions

The function `SimilitudeModel.sphericalEigenvalue` is the normalized Satake transform on torus characters written in principal series coordinates. For a Satake norm pair the upper function evaluated on pullbacks is the corresponding base transform. This gives one prescription for the two character expansions in Labesse (1990), Proposition 9, pp. 526–528.

The principal series Satake formula gives the scalar on the spherical line. The spherical trace formula for subrepresentations then verifies the required value at every embedding, for any operator fixing the level invariants. If the Iwahori invariants are zero, so are the level invariants. The image of the integrated spherical test lies in that space and hence the twisted trace vanishes.

`ordinaryExpansion_of_iwahori` treats an irreducible admissible base representation with Iwahori invariants. It combines character detection, the antidominant model in the spherical case, and the ordinary expansion theorem. The identity twist gives the ordinary distribution.

`twistedExpansion_of_iwahori` treats the upper representation with normalized generator. In the spherical case, transport to the antidominant model and cyclic descent yield an embedding at an antidominant pullback. The twisted spherical expansion applies. Otherwise the ordinary principal series model, descent of stable orbits, twisted elementary levels and the comparison of densities give the nonspherical expansion. Both conclusions use the indicated root data, trace weights, spherical separation and c-function hypotheses, with twisted separation also assumed for the upper conclusion.
