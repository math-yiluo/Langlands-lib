# The adic nearby and vanishing stalks from the finite levels

`adicNearbyVanishingStalkReduction` takes the finite-level stalk theorem as its premise.
At each chart it applies `integralNearbyVanishingStalkReduction` to obtain finite
generation of both integral stalks, and `rationalNearbyStalkReduction` to obtain a
continuous finite model for the rational nearby stalk. These are the two parts of the
first clause of `AdicNearbyVanishingStalkStatement`.

The second clause of the finite-level theorem supplies a system `S` with the
compatibility and finite-level properties. The theorem applies
`rationalVanishingStalkReduction` to this `S` and those properties, giving the
rational finite-model property for the same system. The two clauses together give
`AdicNearbyVanishingStalkStatement`.
