# Twisted Euler trace over reflection-stable cuts

`GLComplex.trace_cuts` expresses the alternating trace through the last
support degree as a sum over **all** reflection-stable cuts of the actual
GL cut complex. The term at a stable cut $s$ is the twisted distribution
of its unsigned operator, multiplied by $(-1)$ raised to the number of
reversal orbits on $s$. The same test and Haar measure occur throughout.
This gives the trace expansion used in twisted Aubert duality in AGIKMS §4.1.

For a cut diagram, `cutOperator` includes a vector in its own coordinate,
reads the reflected coordinate, and applies the unsigned map back to the
original coordinate. This is zero whenever reflection moves the cut.
Projection and inclusion on each homogeneous degree intertwine the group
actions, and the sum of inclusion after projection is the identity. Hence
`BaseChange.twistedDistribution_eq_sum_diagonal` computes the twisted
distribution as the sum of the diagonal distributions. The diagonal operator
is `cutOperator` multiplied by the orientation sign of the reflected cut.

On stable cuts, the degree sign and the orientation sign combine to
`traceWeight`. Summing the fibers of the cardinality map accounts for every
cut exactly once. `reversalSigns` computes the weight by counting the least
element in each orbit. In the GL application, finite length gives
admissibility of the individual induced terms. The support bound makes every
degree above the last support degree zero, so `TraceDiagram.truncate`
removes all those terms from the full sum.
