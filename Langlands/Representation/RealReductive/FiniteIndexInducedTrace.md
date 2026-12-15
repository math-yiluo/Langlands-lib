# Recovery of the trace by compression in finite-index induction

Let $H$ be a normal subgroup with finite quotient $Q=G/H$ and let $π$ be an action
of $H$ by bounded linear operators on a complex Hilbert space $E$. In the model
`finiteIndexInducedAction` the representative $a₀$ chosen for $1∈Q$ belongs to
$H$. The map `finiteIndexInducedIdentityInclusion` places $π(a₀)x$ at the
identity coordinate and zero elsewhere. This compensates for the factor
$π(a₀^{-1})$ in `finiteIndexInducedIdentityEvaluation`.

The two maps compose on $E$ to the identity. The subgroup action formula gives
equivariance of the inclusion, since conjugating $h$ by $a₀$ and then acting on
$π(a₀)x$ gives $π(a₀)π(h)x$. In the other order the composite is the coordinate
projection, which commutes with $H$. Its conjugate by a lift of $j∈Q$ retains
precisely the coordinate $q$ satisfying $qj=1$. Thus the conjugate projections
sum to the identity.

`conjugateCompressionTraceSum_finiteIndexInducedAction` applies
`conjugateCompressionTraceSum_eq_mul` from `FiniteIndexInternalSumTrace` with
scalar one. For every trace-class operator on the induced space, summing the
traces of the compressions over any quotient section recovers its trace.
