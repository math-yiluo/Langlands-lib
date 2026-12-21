# Real level charts for a diagonal block and hyperbolic plane

Work over the real scalar extension $A$ of a finite dimensional simple
rational algebra with involution. `realPlaneLevelChart` generalizes the
variable level chart of `HermitianRealCoarea` to a finite diagonal block.
Its coordinates are a real trace tuple $v$, a vector $x$ in the diagonal
block, a skew element $w$ and a unit $y$. The chart gives the triple
$(x,y,z)$, with $z$ obtained from `hyperbolicLast` for the level
`traceLevelLift` of $v$. It agrees with `realPlaneChart` at the trace
tuples of rational levels. For symmetric diagonal coefficients the block
value is symmetric, so `hyperbolicValue_skew_last` recovers the prescribed
level and the skew parameter. In particular the trace tuple of the output
is $v$.

`exists_measurePreserving_realPlaneLevelChart` constructs additive Haar
measure on trace tuples and left Haar measure on units. Given additive
Haar measures on the diagonal block, the skew space and $A$, the chart
then pushes the product in its four coordinates to the block measure
times two copies of the measure on $A$. First normalize the trace measure
by Haar uniqueness so that `realLevelSkewEquiv` preserves measure. The
level translation subtracting the trace tuple of the block value preserves
measure by fiberwise translation invariance. Permuting factors and applying
`exists_measurePreserving_unitPlaneChart` completes the change of variables.

The chart is continuous. For symmetric diagonal coefficients, the preimage
of a compact set lying in the unit patch is compact. The recovered trace,
block and skew parameters lie in compact continuous images of the set.
The open embedding of units into $A$ gives the compact bound for $y$.
The full preimage is closed in the product of those bounds.
