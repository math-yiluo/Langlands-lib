# Uniqueness of normalized compact germ coefficients

The normalized compact expansion of a determinant-weighted orbital
integral at a fixed slope has coefficients indexed by partitions.
`CyclicCompactGermUniquenessStatement` compares two such expansions at
the same point, with the same character, quotient measure and
uniformizer. The ambient Haar measures, slope parameters of the
prescribed order, and representation universes may be chosen
independently.

The rotation tests in Waldspurger, *Sur les intégrales orbitales
tordues pour les groupes linéaires*, III.4 and V.11, give a common set
of orbital values for the two expansions. Each repeated-shape test is
bi-Iwahori-invariant and fixed by the slope cutoff.
`cyclicCompactGermExpansion_rotation_value` identifies its orbital
value with the signed shape pairing of the coefficients. Canceling the
common nonzero sign gives equality of the pairings for every shape.
`howeGermShapePairing_injective` then identifies the two coefficient
functions.
