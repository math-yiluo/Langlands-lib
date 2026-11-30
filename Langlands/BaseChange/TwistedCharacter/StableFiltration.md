# Twisted distributions on stable filtrations

For an endomorphism preserving every step of a finite representation
filtration, `RepFunctorFiltration.stepEnd` restricts the map to a step and
`RepFunctorFiltration.gradedEnd` descends it to a successive quotient. The
projection intertwines the restricted and descended endomorphisms.

`twistedDistribution_sum_graded` applies short exact additivity of twisted
distributions to adjacent steps. Admissibility passes to each step by its
inclusion into the ambient representation, and to each quotient by compact
open averaging. The resulting trace differences telescope from the zero
step to the ambient representation. This is the distribution calculation
for a filtration preserved by a twisting operator.
