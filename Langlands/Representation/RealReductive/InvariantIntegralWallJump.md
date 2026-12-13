# The jump input for smooth extension

`invariantIntegralWallJump` proves the jump relation required by both extension
reductions. They take the same unrestricted jump relation. The proof uses
`invariantIntegralRegularityReduction` with the [analytic inputs](InvariantIntegralAnalyticInputs.md),
constant term continuity and the Levi formula. This gives bounds on both sides of the
Cayley transform before making a smooth extension across the wall.

`invariantIntegralJumpIdentityReduction` uses `semiregularOrbitalDescent` to express the
two integrals for a compact test by a common local function. `rankOneOrbitalProfile`
computes the difference of the one-sided limits of each derivative. The scalar is
fixed by descent independently of the test and the word. Schwartz approximation and
the derivative bounds pass the identity to general Schwartz functions.
`invariantIntegralJumpRelationReduction` constructs the Cayley Cartan and projection
and uses the bound on one further derivative to obtain the one-sided limits.

For the jump datum and condition I3 see Bouaziz, *Intégrales orbitales sur les groupes
de Lie réductifs* (1994), §3.2, pp. 579–580. For approximation see Wallach, *Real
Reductive Groups I* (1988), §7.1.1, p. 227.
