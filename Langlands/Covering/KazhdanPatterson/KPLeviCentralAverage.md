# Finite central ambiguity in a pushforward measure

The ordered product of lifts can acquire a central factor under translation.
The following internal measure argument avoids choosing that factor measurably.

For a finite group acting on the right by $T$, `centralOrbitSum` sums a
nonnegative test over all group elements. If each transformation preserves a
measure, integrating this sum gives the cardinality of the group times the
original integral by finite additivity of the integral.

In `map_eq_of_central_orbit` two measurable maps into the same space have
invariant pushforwards. Their values at each point differ by a transformation
$T_b$, so their orbit sums agree by the permutation $a \mapsto ba$. Apply the
integral identity to the indicator of each measurable set and cancel the
finite nonzero cardinality. This proves equality of measures even for infinite
mass.

In `measurePreserving_of_central_orbit` the two maps are obtained by translating
before and after a fixed map. Translation on the source preserves its measure,
and translation on the target commutes with each $T_a$. These facts ensure
both pushforwards are invariant under $T$ when the original pushforward is.
The equality just proved then gives invariance under the target translation.
