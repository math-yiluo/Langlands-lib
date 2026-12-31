# One transfer functional for the two trace-zero factors

`Langlands.CentralSimple.traceZeroInnerComparison` proves
`TraceZeroInnerComparisonStatement`. The split pairing on the trace-zero
space $S$ of $\operatorname{End}_E(V)$ is symmetric, invariant and nonzero.
By `traceZeroInvariantForm` it is therefore
$B(s,t)=l(\operatorname{tr}_E(st))$ with $l:E\to K$ surjective and $K$-linear.

Take a reduced-trace-zero element $x\in D$ and the lift $z\in L\otimes_K S$
provided by the comparison hypothesis. Let $F_L$ be the scalar extension of
$l\circ\operatorname{tr}_E$ on the full endomorphism algebra. Using the
extended inclusion of $S$ in that algebra, `TraceTransfer.extend_pairing`
gives the following equalities in $L$.

$$q(x)=B_L(z,z)=F_L\big(e(1\otimes x)^2\big)
=F_L\big(e(1\otimes x^2)\big).$$

The last expression equals $l(\operatorname{Trd}_{D/E}(x^2))$ in $L$ by
`TraceTransfer.extend_trace`. Injectivity of $K\to L$ proves the required
identity in $K$. This uses the assumed comparison on each $x$ separately
and needs no linear choice of lifts.
