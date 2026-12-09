# Operator-norm smoothness of compact test jet evaluation

Let \(K\) be compact in a real normed space \(W\). A compact test jet of order
\(q\) consists of the derivative coordinates through order \(q\) of a
\(C^q\) function supported in \(K\). The coefficient space \(F\) is normed
over the real and complex numbers with commuting scalar actions.
`CompactTestJetOperator` uses the supremum norm of the derivative coordinates
on its source.

`compactTestJetCoordEval` evaluates the derivative coordinate of order \(i\)
at a point of \(W\). Its operator norm is at most one. For \(i<q\), the map
from the point to this operator is \(1\)-Lipschitz in the operator norm.
These bounds follow from the supremum norm on each coordinate and the real
mean-value inequality applied to the \(i\)-th derivative of a test function.

With compatible real and complex scalar actions, for \(i+m<q\),
`contDiff_compactTestJetCoordEval` proves that this operator-valued map is
\(C^m\) over the reals. The derivative is the next coordinate, with the
first multilinear argument curried as the direction of differentiation.
On a ball of radius \(\varepsilon\), the Lipschitz bound for the next
coordinate bounds the first-order remainder by
\(\varepsilon\|y-x\|\|j\|\) on every jet \(j\). This estimate gives
differentiability in the operator norm. Induction on the order of
differentiability then proves the stated regularity.
`contDiff_compactTestJetEval` applies that result at order zero using
`continuousMultilinearCurryFin0` to recover ordinary function values.
