# The ordinary discrete trace from the continuous cell diagonal

`KPOrdinaryWordCellStatement` is a cutoff formula for the ordinary
rank-two restricted action $B$ attached to a smooth compact kernel at
infinity and Schwartz–Bruhat functions at $V$. Take a number field with
compact additive adelic quotient. Use the topology and measure hypotheses
of the statement, in particular finite volume for the norm-one quotient.
Assume the compression of $B$ to the discrete spectrum is trace class.
There is no condition of sphericality at infinity.

Use a Haar measure $α$ on the split coordinate and put
$c=\mathrm{kpTraceLinearSplitScale}(K,1,α,1)$. For a mixed word $l$
outside $V$ let $W_l$ be the ordinary word operator and
$M=\mathrm{jointMomentScale}(V,l)$. The action normalized for the
norm-one convolution is $J=M^{-1}c\,W_l B$. Precompose $J$ with the
orthogonal projection onto the complement of the discrete spectrum and
transport the resulting operator to the norm-one quotient by
`kpTraceLinearUnitary`. Denote this operator by $Q$.

Choose any `PeriodCells` family $b$ on that quotient. Its diagonal of
$Q$ uses the limiting matrix coefficients on normalized indicators of
shrinking cells. For any compact measurable windows $D(r)$ with omitted
mass tending to zero and any complex $z$, the ordinary joint period for
$l$ with scale $z$, minus
$$
 Mz\int_{D(r)} b.\mathrm{diagonal}(Q)(x)\,dν(x),
$$
tends to $zc$ times the trace of the discrete compression of $W_l B$.
Here $ν$ is `ordinaryPeriodMeasure K 1`. The source passed to the ordinary
period is the unaveraged infinite kernel in joint coordinates.

This identity combines the inserted test from `kpOrdinaryWordConvolution`,
the change of normalization in `kpJointLinearOperator.canonical`, the
unitary realization of the norm-one action and the subtraction of a
trace-class summand in `kpQuotientConvolution.cutoff`. It leaves the cell
integral on the continuous spectrum unevaluated.
