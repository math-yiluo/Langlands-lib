# Matching pairs with integral covering traces

For a trace place $p$, a family of genuine terms and any test pair $x$,
`KPTracePlace.integralDominatingPair` proves `IntegralDominatingPairStatement`.
It gives a matching pair $y$ whose covering traces are natural numbers. Each
term with nonzero covering trace at $x$ has positive covering trace at $y$.
There is no finiteness condition on the family, and $x$ need not match.

The construction combines the compact subgroup argument of
`exists_kpIntegralTraceTest` with the local matching neighborhood in
`kpWeightedTraceDiscreteness`. Choose a compact open subgroup in that
neighborhood small enough that the covering test in $x$ is bi-invariant.
The normalized indicator has trace equal to the dimension of the fixed
vectors. If this dimension is zero, every test in the same Hecke corner
has zero trace, including the covering test in $x$.

Write the central Haar measure provided by local matching as $A$ times the
one fixed at $p$. Match $A^{-1}$ times the normalized indicator with respect
to the former measure. By `kpTrace_centerAverage_rescale` the same linear
test matches the normalized indicator itself for the latter measure, for
every character in `KPTracePlace.Matches`. The linear trace can be complex.
