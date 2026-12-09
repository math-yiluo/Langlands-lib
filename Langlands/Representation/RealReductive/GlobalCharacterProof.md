# Global character from a compact-type multiplicity bound

`Langlands.RealReductive.globalCharacter` proves
`Langlands.RealReductive.GlobalCharacterStatement`. It gives the global
character distribution for the representations in the statement, together with
trace class of the slice operators on \(^{0}G\) and their slice trace graph on
the specified split-character block.

The global and slice trace-class assertions come from
`GlobalCharacterTraceClass`. The compact-type multiplicity inequality bounds
the square sum of the compact integrated action in a Hilbert basis. Averaging
over the maximal compact lifts this estimate to Hilbert–Schmidt operators
for compactly supported continuous weights on each group.
Dixmier–Malliavin factorization expresses a smooth compactly supported
weight as a finite sum of convolutions. Each integrated convolution is a
product of two Hilbert–Schmidt operators and is trace class.

The measurable equivalence from the top subgroup to the full group
transports the comap of the Haar measure back to the given Haar measure.
Changing variables in the vectorwise integral identifies the unique operator
in `HasGlobalTrace` with the bounded integrated action of the test. Its
trace-class property ensures that the choice defining `character` is defined
by this trace. The integrated action is complex-linear in the test, and the
operator trace is additive and homogeneous on trace-class operators.

On a fixed compact subset \(L\) of an exponential chart target,
`ManifoldTestFunction.ofChartTest` pulls back tests and extends them by zero.
The inverse-chart image \(S\) of \(L\) is compact and contains the supports
of these extensions. For the operator integrated against the extension of
\(\varphi\), the operator norm is at most \(B\,\mu_G(S)\,p_0(\varphi)\),
where \(B\) bounds the representation operator norms on \(S\)
and \(p_0\) is the order-zero seminorm. Thus the integrated action is
continuous as a map from the fixed-support test space into bounded operators.
For a Hilbert basis, the finite sums of diagonal coefficients give continuous
linear functionals on that test space. For each test their values are bounded
by the sum of the absolute diagonal coefficients, and they converge to its
operator trace. The fixed-support test space is Baire. Banach–Steinhaus gives
equicontinuity of the finite sums and therefore continuity of their
pointwise limit. `TestFunction.limitCLM` uses these continuous linear
functionals on fixed supports to give the character functional on the
whole open chart target.

For the slice, `hasTraceOn_iff_integratedOperator` identifies the trace
graph with trace class and the value of the operator trace. The
definition of `sliceCharacter` supplies this value.

The global trace-class conclusion corresponds to Knapp,
*Representation Theory of Semisimple Groups* (1986), Theorem 10.2, p. 334.
The split-central covariance convention comes from Kottwitz,
*On the λ-adic representations associated to some simple Shimura varieties*,
Invent. Math. 108 (1992), §4, equation (4.1), printed p. 660.
The real integration over \(^{0}G\) follows the Library's `IntegratedOperator`
construction.
The factorization used here is Dixmier–Malliavin, *Factorisations de
fonctions et de vecteurs indéfiniment différentiables* (1978),
Théorème 3.1, p. 6 of the English translation.
