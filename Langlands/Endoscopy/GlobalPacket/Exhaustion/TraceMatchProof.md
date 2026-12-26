# A matched pair of unit vectors

`traceMatch` proves `TraceMatchStatement` for the joint operator algebra
$A\subseteq B(H)\times B(K)$. In particular the argument allows infinite
dimensional Hilbert spaces and needs no unit in $A$.

## Extending the test identities

Call a pair $(X,Y)$ weakly approximable if it satisfies every equality

$$
\operatorname{tr}(XB)=\operatorname{tr}(YD)
$$

with trace class factors $B,D$ that holds on $A$. This is the predicate
`Weak`. Such pairs are closed under addition, scalar multiplication,
adjoints and multiplication. For products, first apply one pair to the
test factors multiplied by the second pair. Cyclically permuting the
trace brings the second pair to the front, where its defining property
applies to the original test factors multiplied on the other side. For
adjoints, take the adjoints of both factors, cycle the trace, and conjugate.
These steps use cyclicity `operatorTraceCyclicity`, the conjugation
formula `operatorTrace_adjoint`, linearity `operatorTrace_add` and
`operatorTrace_smul`, and the ideal properties `isTraceClass_postcomp`,
`isTraceClass_precomp` and `isTraceClass_adjoint`.

Among weakly approximable pairs of finite rank, one component vanishes
exactly when the other does. Indeed, equal trace on products in $A$ first
gives $\operatorname{tr}(cX)=\operatorname{tr}(dY)$ for each $(c,d)\in A$
by cyclicity and weak approximability. Finite rank gives trace class by
`operatorTrace_finite_compression`, so one may now use $(X,Y)$ as test
factors for the weakly approximable pair $(X^*,Y^*)$. The resulting
traces of $X^*X$ and $Y^*Y$ coincide. Such a trace vanishes only for the
zero operator, by summing the squared norms on a Hilbert basis with
`operatorTraceBasis` and using the dense span of the basis.

## Obtaining a finite rank pair

Normalize any nonzero pair in $A$ to have maximum component norm one and
multiply its adjoint by it. Both components are now positive contractions
and at least one has norm one. Trace class implies compactness by the
factorization `traceClassFactorization` into two Hilbert–Schmidt
operators, the first of which is compact by `hilbertSchmidtCompact`. For either
component $T$ take the averages of $T^i$ for $1\leq i\leq n$. Each pair
of averages belongs to $A$. The mean ergodic theorem (Mathlib's
`ContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection`)
gives strong convergence to the fixed space projection, since
multiplying the average starting at exponent zero by $T$ leaves the
limiting projection unchanged. Uniform boundedness (`banach_steinhaus`)
and continuity of the trace against a trace class factor
(`operatorTrace_comp_tendsto_of_strong`) imply `Weak` for the pair of
projections. The eigenspaces for eigenvalue one are finite dimensional
by compactness. For the component of norm one, positivity puts one in
its spectrum, and for a compact operator a nonzero spectral value is an
eigenvalue, so its fixed space is nonzero.

## Reducing the rank

Choose a weakly approximable finite rank pair $(X,Y)$ of least positive
first rank. Take unit vectors in the two ranges. For $(c,d)\in A$ let
$z$ be an eigenvalue of the orthogonal compression of $c$ to the range
of $X$. The new pair

$$
\bigl(X^*(cX-zX),\ Y^*(dY-zY)\bigr)
$$

is weakly approximable. Both operators factor through the corresponding
original ranges. On the first range the eigenvector belongs to the
kernel of the outgoing map, since the error under $c-z$ is perpendicular
to that range. Rank–nullity gives strictly smaller first rank. Minimality
forces the first component to vanish, hence also the second. Pairing
these identities against preimages of the chosen unit vectors gives
the common coefficient $z$. The vectors were fixed before choosing the
test, as required.
