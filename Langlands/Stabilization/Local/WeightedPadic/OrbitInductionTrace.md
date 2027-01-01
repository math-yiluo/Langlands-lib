# Computing a twisted trace from evaluation maps

`EvaluationModel.trace` adapts the compact diagonal argument of
[InductionKernelProof](../InductionKernelProof.md) and
[InductionTraceProof](../InductionTraceProof.md) to the quotient spaces in
[GradedMackeyCells](GradedMackeyCells.md). Both actions are admissible.
There is no temperedness or invertibility requirement.

For a measured chart $L$ with embedding $i$, twisted origin $z$, radical $U$
and square root $r$, an `EvaluationModel` identifies vectors $v$ with their
functions $x\mapsto e(\rho(x)v)$. The translates of $e$ separate vectors
and give every locally constant section with left transformation
$r(m)/r(1)\,\pi(m)$ under $i(m)u$. The ambient twisting operator $A$
intertwines with the given character, and evaluation of $\rho(z)A$ gives
$r(1)Be$. These laws imply that evaluation at $x$ of the twisted action at
$x^{-1}i(m)z\alpha(uk)$ gives $\omega(k)r(m)\pi(m)B$ applied to the
value at $k$. Here $\omega$ is trivial on $U$.

Apply `TwistedIwasawa.twistedIwasawa` after pairing with an arbitrary
linear functional. Each entry $b(x,k)$ of `InductionEntries.inductionEntries`
now acts by the integrated action of $\pi$ followed on the right by $B$.
The entry covariance and translation of the integrated action show that
each column applied to a vector lifts to a section. All columns and the
image of the integrated twisted operator lie in a single finite-dimensional
space of open-subgroup invariants. On this space the compact integral is a
finite weighted sum of column maps composed with evaluations. Cyclicity
through the finite-dimensional space gives the downstairs trace on each
diagonal entry. The same weights sum those entries to the normalized
constant term, proving the distribution identity with `Graded.induce`.
