# Support and finiteness through orbital limits

`LimitHoweStatement` isolates two consequences of a pointwise limit
of the form used in Waldspurger, *Une formule des traces locale pour les
algèbres de Lie p-adiques* (1995), III.2 and III.3(a), p. 49, and IV.1,
p. 54. It is a general lemma about tests and linear functionals.

Let \(D_k\) be complex linear functionals on the Schwartz–Bruhat tests
of an additive space \(V\), with points \(Z_k\) in \(V\). Assume that
\(D_k(f)=0\) whenever \(f(g Z_k)=0\) for all \(g\) in the acting family
\(H\). A family of points \(X_i\) has representatives in a common
compact set under this action. Suppose for every \(i,f\) that
\[
  \sum_{k\in s(i,b)} c(i,b,k)\,D_k(f)
\]
has a limit as \(b\) tends along a nontrivial filter depending on \(i\).
For every neighborhood of \(X_i\), eventually all \(Z_k\) occurring in
that finite sum must lie in the neighborhood.

Then the limits define linear functionals \(J_i\) satisfying
`OrbitNeighborhoodSupport`. In particular \(J_i(f)=0\) if \(f\)
vanishes on the saturation of some neighborhood of \(X_i\). For a group
of periods \(L\), `periodSpan D L` is the span of the restrictions of
the \(D_k\) to \(L\)-invariant tests. Whenever this span is finite
dimensional, it contains `periodSpan J L`. Hence Howe finiteness passes
from the approximating family to the limits.

In III.2 one takes \(b\) to be a generic central shift toward zero, with
indices covering the Levi terms at the shifted element. Such terms can
have non-toral stabilizers. Neither a bound on individual coefficients
nor convergence of the summands separately is required. Existence of
the pointwise limits and, for the finiteness implication, control of
the span of the shifted family are separate hypotheses.
