# The norm-twisted similitude tensor realization

`AutomorphicTensorFactors.multiplierTwist` multiplies the realized
automorphic functions by the adelic norm of the multiplier to
the power `e/2`. It keeps the tensor product of the same two
vector spaces and their linear isomorphism to the realized space.
The compact and finite actions are twisted by the corresponding
components of the character. The archimedean Lie action is shifted
by the scalar multiplier differential.

The compact and finite covariance follow from right translation
of a product with a character. Lie covariance follows from the
product rule, with an additional operator that acts by the
multiplier differential on the archimedean factor.
`ClozelMultiplierTwistedPair` supplies the Harish-Chandra
conditions and preservation of archimedean irreducibility and
admissibility. The finite twist preserves irreducibility as a
character twist and admissibility because its kernel is open.

`clozelFiniteMultiplierCharacter_unitary` uses compatibility of
the adelic comparison with the finite unitary inclusion and the
triviality of the multiplier on the unitary group. The resulting
finite restriction has the same action of the finite adelic
unitary group as before twisting.
