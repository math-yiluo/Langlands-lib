# Irreducibility in a strip of width one

## Real exponent of a complex twist

Let π be a unitarizable smooth complex representation of GL_n over a
p-adic field. `unitaryExponentData_complexTwist` takes the twist of π
by the complex determinant power with parameter s. Its real exponent
relative to π is Re(s). Removing that exponent leaves a twist of
modulus one, which carries the invariant positive form of π over to the
twisted representation. A unit-modulus twist also preserves square
integrability modulo the center.

## Products of square-integrable blocks

`squareIntegrable_induced_irreducible_of_re_sub_lt_one` concerns
blocks of positive total rank N. Each block is an irreducible,
unitarizable smooth complex representation that is square-integrable
modulo the center. The parameters satisfy |Re(s_i − s_j)| < 1 for every
pair i, j. Under these hypotheses the normalized induction of the
twisted blocks is irreducible.

The proof needs the irreducibility of each block, because the
special-head classification applies only to irreducible twisted blocks.
The classification assigns a cuspidal segment to each twisted block.
Because all real parts of parameter differences have absolute value
less than one, the exponent gap for precedence makes these segments
pairwise unlinked. The irreducibility theorem for unlinked special heads
then gives irreducibility of their normalized induction. This is the
short-interval case of the linkage criterion used by Mœglin and
Waldspurger in *Le spectre résiduel de GL(n)*, §I.6 and §I.8.
