# Local scalar fixed pairs for genuine discrete Levi summands

For an action of the adelic covered Levi, `HasLocalLeviScalars` means that
at the given tame place every local Levi element has scalar coefficients
on pairs of vectors fixed by the intersection with the normalized split
integral level. `HasLeviScalars` asks for this at almost every tame finite
place. Both tests allow the level-fixed space to be zero.

`LeviSummand.leviScalars` establishes the latter property for each
genuine irreducible summand of the Levi quotient in rank greater than
one, with nonempty block shape and Mezo's first assumption. The shape
is expressed using positive sizes $l_i+1$ and a proof of their sum.

The proof first treats a general genuine isometric irreducible action
with genuine full block factors in ranks greater than one. The twisted
Levi inclusion carries the local coefficient to the adelic coefficient
using the inverse place equivalence. Hence the local action is genuine.
At places supplied by `eventually_blockScalars_of_factors`, the comparison
`twistedLeviMap` and `HasBlockScalars.localize` give the scalar tests on
the individual local power blocks. The tame torus formulas, normalized
splittings and residue conditions allow `HasScalarPowerBlocks.levi` to
extend the tests to the whole local Levi. Finally `inRank` supplies lower
rank covers with the same coefficient character. The blockwise gcd
condition in Mezo's first assumption gives `LeviSummand.genuineFactor`
for all required blocks.
