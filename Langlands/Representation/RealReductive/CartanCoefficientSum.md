# Finite sums of characters on the ρ-cover

For connected real points and a θ-stable Cartan subalgebra, the regular
points of its ρ-cover form a dense set. A root is nonzero on the Cartan in
`⁰𝔤`, since it vanishes on the central split summand. At any cover point,
translating the lifted exponential of a direction on which the root is
nonzero gives a curve along which the root character has nonzero
derivative. Its level set at one therefore has empty interior. The
regular set is the finite intersection of the resulting open dense
complements.

`rhoCoverCharacterSum` evaluates a finitely supported family of complex
coefficients as a continuous function on the ρ-cover. If two sums agree on
the regular set, continuity makes them agree everywhere. The linear
independence of distinct monoid homomorphisms into `ℂ` then gives equality
of the coefficients.

The finite expansion in `IsRhoCoverCoefficient` corresponds to a family
whose value at the specified continuous character is the specified
coefficient. To pass to a family, add the specified character's coefficient
to the finite sum of the others. To recover the expansion, take that
character out of the enlarged support. Consequently, if the Weyl
denominator multiples of the summands in a finite sum all have character
expansions, the coefficient of the sum is the sum of their coefficients.
A nonzero coefficient thus occurs in at least one summand.
