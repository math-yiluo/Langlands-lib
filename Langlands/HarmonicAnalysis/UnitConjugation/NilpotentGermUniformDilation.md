# Uniformity of the nilpotent germ expansion along nearby rays

`IsNilpotentDilationFamily t x R` says that `R` is a sequence of
distributions on the algebra with two properties. The distribution at level `k`
is invariant under conjugation by the units of the algebra and annihilates every
test that vanishes on the closure of the conjugacy orbit of the point
`(t ^ 2) ^ k • x` of the ray through `x`. This is membership in
`invariantSupportedIn` of that singleton; it allows support on the whole
closed orbit, not only at the point. Each level is the previous one
precomposed with dilation of tests by `t⁻¹ ^ 2`.

`eventually_uniform_nilpotentGermDilation` assumes the nilpotent germ
expansion, an element `t` of absolute value less than one, a continuous family
of elements `x p`, and for each parameter `p` a dilation family along the ray
through `x p`. It also assumes that at each fixed level every test evaluation
is locally constant at a selected parameter `p₀`. Its conclusion is that, for
each test, there is a level `N` such that for all parameters near `p₀` the
evaluations at every level `k ≥ N` agree with those at `p₀`.

For one additional test, a single coefficient neighborhood works for that
test and the finitely many dilated dual tests of the nilpotent expansion.
Continuity and contraction place all sufficiently late dilates of all
nearby parameters in this neighborhood. Local constancy identifies the
dual test values at the first such level. The expansion on the dilated
dual tests gives a fixed recurrence for those values and propagates the
equality. Applying the expansion to the additional test gives equality
uniformly at all later levels.

This allows a parameter converging to a regular direction to be replaced
by that fixed direction in a sufficiently late dilation comparison.
