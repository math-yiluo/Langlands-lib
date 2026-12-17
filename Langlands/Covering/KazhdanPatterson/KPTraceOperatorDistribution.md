# Local distributions from traces on a discrete quotient

`kpTraceOperatorDistribution` proves `KPTraceOperatorDistributionStatement`.
Let $G$ be a locally compact second countable Hausdorff group with a
bi-invariant Haar measure, $\Gamma$ a discrete subgroup and $X$ a
topological group. Suppose a complex-linear assignment $f\mapsto F_f$
sends Schwartz–Bruhat tests on $X$ to continuous compactly supported
functions on $G$. Assume that each conjugation on $X$ is realized on
these functions by a conjugation on $G$. Suppose also that for each $f$
the integrated right action of $F_f$ has a trace in the sense of
`kpTraceOperatorTrace` on $\Gamma\backslash G$.

Then there is a conjugation-invariant distribution $T$ on $X$ such that
`kpTraceOperatorTrace` holds for $F_f$ and $z$ exactly when $T(f)=z$.
This is an algebraic distribution. The hypotheses require no topology on
the assignment $f\mapsto F_f$.

The result is derived from uniqueness of compatible measures and cyclicity
of the operator trace. It allows a trace on a quotient to be tested by local
density when a single tensor factor varies.

`kpTraceOperatorTrace.onQuotient` first identifies any two choices of the
quotient measure using `IsCompatible.unique` with counting measure on the
discrete subgroup. Fix the measure afforded by the zero test and realize
all operators on that Hilbert space. The integral formula determines each
operator uniquely. Compact support and continuity of the weights and
continuity of the right action on each vector allow addition inside the
integral. Scalar multiplication and trace linearity then give a distribution.
For conjugation by $b$ on the argument of $F_f$, bi-invariance of Haar
measure identifies the operator with $R(b^{-1})A_f R(b)$, where $R$ is the
right regular action and $A_f$ the original operator. `operatorTraceCyclicity`
gives equality of the traces.
