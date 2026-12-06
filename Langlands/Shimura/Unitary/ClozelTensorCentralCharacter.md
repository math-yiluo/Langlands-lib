# The CM scalar character of the similitude tensor factor

`ClozelSimilitudeTensorRealization.cmCentralCharacter` restricts the central
character of the chosen closed similitude summand to the ideles of the imaginary
quadratic subfield, after multiplying by the similitude norm twist. The original
central character is trivial on the principal central points because these act
trivially on the quotient. The norm twist is also trivial on them by the product
formula, so the scalar character descends to an idele class character.

The finite action comparison uses a nonzero vector in the archimedean factor.
The resulting tensor slice embeds the finite factor in the closed summand and
intertwines finite right translation. The scalar action there and the multiplier
twist give `multiplierTwist_finiteAction_cmScalar_local` at every finite place.
On the rational scalar subgroup, the twist restores the norm of the original
scalar character. This gives `twistedCentralCharacter_rationalScalar`.
