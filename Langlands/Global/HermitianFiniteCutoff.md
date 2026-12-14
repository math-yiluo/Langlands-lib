# Restricting one finite hyperbolic coordinate

`finitePlaneCharacter` evaluates the inverse of `adelicFramePhase` on the
finite hyperbolic plane, with the other variables zero. The cross terms in
`framePair` give additivity of this character in the last variable.

`norm_framePhaseIntegral_finite_cutoff` compares the absolute phase integrals
of a real Schwartz function times two finite indicators. For a compact
additive subgroup $U$ and a measurable subset $S$ of $U$, the box
$U\times S\times U$ gives at most the norm obtained from $U^3$, at each
frequency separately.

The argument is an application of additive character orthogonality.
Translation by an element of $U$ forces the integral of a nontrivial
character on $U$ to vanish. For a character trivial on $U$ the integral
is the measure of $U$. Thus the last integral in the hyperbolic pair is
real and nonnegative. Fubini and monotonicity give
`norm_integral_character_cutoff`. Finally, uniqueness of additive Haar
measure lets us use a product measure up to a common scalar. Splitting
the phase into the real, first finite and hyperbolic factors leaves just
the hyperbolic estimate.
