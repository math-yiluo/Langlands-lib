# Nilpotent support under nonstandard transfer

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VI.5.6 (4)–(5), p. 698, pass from matching tests to transport
of stable geometric distributions supported on the nilpotent cone.
`NonstandardNilpotentStatement` isolates the support argument, under
an explicit hypothesis on the local invariant functions.

Use the stable test quotients of [NonstandardOrbital](NonstandardOrbital.md)
with their chosen ambient Haar measures and discriminant normalization.
Since the groups in the triple are semisimple, `nilCone` uses nilpotence
of $\operatorname{ad}X$. For the quotient map $q$, `nilDual q` is the
subspace of the algebraic dual annihilating $q(f)$ whenever the closed
support of $f$ misses this cone.

On each Lie algebra assume a continuous real function with zero set
exactly the nilpotent cone. `NilParameter.pullback` asks that composition
with any smooth complex-valued function vanishing near zero be smooth
in the local test convention. At finite places this means locally
constant. `CommonParameter` requires one value on all the rational
orbits in each pair of corresponding regular stable classes. It is
expressed on all translates of the representatives in each measured
row. These conditions let scalar cutoffs preserve equality of orbital
sums while forcing vanishing near the cone.

Given such parameters and an isomorphism identifying the stable test
quotients by (4), a test supported off the nilpotent cone has a matching
test supported off the other cone, in both directions. There is a
unique complex linear equivalence $E$ between the two `nilDual` spaces
characterized, for every matching pair, by
\[
 d(q_1(f))=(Ed)(q_2(g)).
\]
The equivalence concerns support in the stable algebraic dual. The
statement does not construct the invariant functions or the analytic
transfer and does not identify the geometric subspaces of the dual.
