# Normalizing the isolated summand

The theorem `outerSupport` proves `OuterSupportStatement`.

`outerSupport` first detects a source test with nonzero operator trace
at the distinguished place $i_0$ and at every auxiliary place. In the
full group case, temperedness makes the Arthur component zero.
`outerRemoval` supplies a supported test with nonzero packet operator
value, and `fullLocalization` realizes that value in the local model.
For the identity subgroup alternative the inclusions, projections and
integrated actions give an operator model. `tableTrace` identifies its
trace on extended tests, so detection follows from `TablePlace.detect`
or `twoCosetDetection`.

`leviIsolation` gives independence on the product of Levi test spaces.
Evaluating any relation among the archimedean factors at tests supplied
by `RealizesLevi` gives the corresponding relation on that product.
With the factorization and transfer clauses of `simultaneousTests`,
`restrictedComparison` then isolates one scalar $a$ on all matching
pairs at the distinguished place.

For each supported packet test, `fullLocalization` realizes its operator
value and transports every ordered match to a match of the same
localized test, preserving the stable value. Thus $a$ is also a scalar
of proportionality for all supported packet matches. The second part
of `outerRemoval` gives $a=1$ and the packet identity. Substituting in
the original proportionality proves the identity on the distinguished
test space.
