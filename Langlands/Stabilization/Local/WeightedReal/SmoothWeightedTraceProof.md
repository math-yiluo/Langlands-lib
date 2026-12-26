# Closed weights and smooth convolution factorization

`smoothWeightedTrace` proves `SmoothWeightedTraceStatement`. It gives a
fixed-representation argument for the extension in Waldspurger, *La formule
des traces locale tordue*, arXiv:1205.1100v2, §5.4, of the weighted
character of §2.7 from compact-finite tests to all smooth compactly
supported tests. The proof combines four steps: a closed graph argument for
the weighted operators, smooth convolution factorization for trace class,
continuity of the trace on each chart, and uniqueness by density of the left
\(K\)-finite tests.

Write \(V\) for the space of the ordinary representation \(\pi\),
\(I(f)=\int_G f(g)\pi(g)\,d\mu(g)\) for the integrated operator of a
smooth compactly supported test \(f\), and \(B=\tilde\pi(\delta)\). The
weight \(W:D\to V\) has closed graph in \(V\times V\), and \(D\) contains
the smooth vectors and the \(K\)-finite vectors \(F\).

## Closed graphs

By `isSmoothVector_integratedManifoldTestAction` the range of \(I(f)\)
consists of smooth vectors, so it lies in \(D\). For fixed \(f\) the graph
of \(x\mapsto W(I(f)x)\) is the inverse image of the closed graph of \(W\)
under the continuous map \((x,y)\mapsto (I(f)x,y)\). The closed graph
theorem for the Hilbert space \(V\) makes this everywhere defined map
bounded. Pointwise linearity in \(f\) gives the linear family of bounded
operators \(L(f)=W\circ I(f)\) in `weight_family`. Put \(A(f)=L(f)B\);
`precompose` is this composition. By construction
\(A(f)x=W(I(f)Bx)\) for every vector \(x\), which is the defining
equation in the statement.

Continuity of \(f\mapsto A(f)\) is checked on tests supported in a fixed
compact subset \(L\) of a chart target. There the integrated action is
continuous in operator norm: `continuous_integral_chart` bounds
\(\|I(f)\|\) by the order-zero seminorm of the chart test, times the
measure of the compact image of \(L\) in \(G\), times a bound for
\(\|\pi(g)\|\) on that image. For a pair \((f,S)\) of a chart test and a
bounded operator, the conditions
\[
  \bigl(I(f)Bx,\,Sx\bigr)\in\operatorname{graph}(W)
  \qquad(x\in V)
\]
are each closed, so their intersection is closed, and this intersection is
the graph of \(A\) on chart tests. `weight_continuous` then applies the
closed graph theorem for linear maps between Fréchet spaces
(`Langlands.Analysis.FrechetClosedGraphLift`), from the space of smooth
tests with support in \(L\) to the Banach space of bounded operators on
\(V\). This space is first countable because its iterated
derivatives of all orders embed it in a countable product of normed spaces,
and
`Langlands.Analysis.CompactTestCompleteness` supplies its completeness and
the Baire property.

## Trace class by convolution factorization

`trace_class_weight` uses the closed linear realization of the real
reductive group to apply the Dixmier–Malliavin theorem
`exists_eq_sum_gardingKernelConvolution`. It writes a smooth compactly
supported test \(f\) as a finite sum of convolutions \(a*b\) with smooth
compactly supported factors. For the same left Haar measure,
\[
  I(a*b)=I(a)I(b), \qquad L(a*b)=L(a)I(b),
\]
the first by `integratedCompactSupportAction_convolution` and the second on
each vector from the defining formula for \(L\). The multiplicity bound on
\(K\)-types gives trace class for \(I(b)\) by
`isTraceClass_integrated_globalTest` in
`Langlands.Representation.RealReductive.GlobalCharacterTraceClass`. The
factor \(L(a)\) is bounded, so the ideal property of trace class operators
and closure under finite sums give trace class for \(L(f)\). Composing on
the right with the bounded operator \(B\) preserves trace class, so
\(A(f)\) is trace class.

## Continuity of the trace

Linearity of the operator trace on trace class operators gives the linear
form \(J(f)=\operatorname{tr}A(f)\) (`trace_map`). On each chart with fixed
support, `continuous_trace_on_compactTests` from
`Langlands.Representation.RealReductive.GlobalCharacterProof` yields
continuity: in a Hilbert basis the finite partial sums of diagonal
coefficients are continuous linear forms, pointwise bounded by the absolutely
summable diagonal, and the Banach–Steinhaus theorem on the Baire space of
tests with fixed support makes their pointwise limit continuous. For both
\(A\) and \(J\), `continuous_from_charts` passes from tests with fixed
support to tests on each open chart and then to `testTopology`, which by
its definition is the finest locally convex vector space topology making
the extensions by zero from the open charts continuous. `trace_continuity` assembles the two continuity
statements.

## Finite weighted traces and uniqueness

On a left \(K\)-finite test, `finiteWeightedTrace` from
`Langlands.Stabilization.Local.WeightedReal.FiniteWeightedTraceProof`
uses admissibility to supply the finite-rank operator realizing the finite
weighted trace for \(W|_F\). Its values on all vectors agree with those of
\(A(f)\), so `finite_comparison` identifies the two operators and the
finite weighted trace equals \(J(f)\).

Finally `compactFiniteTests_density` from
`Langlands.Stabilization.Local.WeightedReal.CompactFiniteTestsProof`
applies to the action \(g\mapsto k^{-1}g\) of \(K\), realized through the
smooth ambient family \((g,h)\mapsto h^{-1}g\) on \(G\times G\); this is
`dense_left_finite`. Two continuous linear forms with values in the
Hausdorff space \(\mathbb C\) that agree on this dense subspace agree on all
smooth compactly supported tests, which is the uniqueness clause.
