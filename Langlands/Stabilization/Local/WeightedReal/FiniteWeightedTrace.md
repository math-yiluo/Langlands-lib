# Weighted trace in a twisted group chart

Waldspurger, *La formule des traces locale tordue*, arXiv:1205.1100v2,
§2.7 takes the trace of the weight at zero composed with the integrated
twisted induced representation. `FiniteWeightedTraceStatement` gives the
trace construction for **any** twisted Hilbert representation admissible
for the subgroup in question, with a linear weight on its finite vectors.
It applies after choosing the induced representation and constructing
the weight. Regularity of the intertwining family and independence of
the parabolic are separate issues.

Let \(G\) be a Hausdorff second countable real Lie group modelled on a
finite dimensional real normed space \(E\), with left Haar measure
\(\mu\). Let \(X\) be a twisted space for \(G\), let \(\delta\in X\),
and write \((\pi,\widetilde\pi)\) for an `OmegaRepresentation` on the
Hilbert space \(V\). Suppose \(\pi\) is admissible for \(K\subseteq G\)
in the sense of `IsAdmissibleLC`. Use \(g\mapsto g\delta\) as the
chart on \(X\), transporting the group measure along this map.

In this chart let \(T\) consist of smooth compactly supported tests
\(f\) whose translates \(g\mapsto f(k^{-1}g)\), \(k\in K\), span a
finite dimensional space. This left finiteness suffices, so the result
includes the two-sided finite tests of §2.7. Let \(F\subseteq V\) be
the \(K\)-finite vectors. The integrated operator
\[
   U(f)x=\int_G f(g)\pi(g)\widetilde\pi(\delta)x\,d\mu(g)
\]
has finite rank and takes values in \(F\).

For every complex linear \(W:F\to V\) there is a unique linear form
\(J\) on \(T\) satisfying `HasFiniteWeightedTrace` for \(U(f)\) and
\(J(f)\) at each test, and the identity-weight comparison below.
The trace condition means that \(x\mapsto W(U(f)x)\) is represented
by a bounded finite-rank trace-class operator \(L\) on \(V\) and
\(J(f)=\operatorname{tr}(L)\). It requires no continuity of \(W\).

When \(W\) is the inclusion and \(f(g)=\varphi(g\delta)\),
`OmegaRepresentation.HasTrace` holds for \(\varphi\) with value
\(J(f)\). That predicate integrates on the top subgroup with
\(\mu\) pulled back by inclusion, giving the same normalization.
