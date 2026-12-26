# Cancelling the proper terms in the trace difference

The theorem `adelicTraceReduction` proves `AdelicTraceReductionStatement`.
It applies to the full family in Mœglin–Waldspurger, *Stabilisation de
la formule des traces (tordue)*, vol. II, X.5.11, p. 1219, and to the
comparison on null tests with the proper family in X.5.8, pp. 1217–1218,
in the form described in `AdelicTraceReduction.md`. It uses the theorems
`adelicProperComparison` (module `AdelicProperComparisonProof`), which
proves `AdelicProperComparisonStatement`, and `adelicDiscreteDecomposition`
(module `AdelicDiscreteDecompositionProof`), which proves
`AdelicDiscreteDecompositionStatement`.

## The first equality

`E.WeightedTransfer H` applied to the geometric induction hypothesis
gives `E.proper.LocalComparison`. Together with the hypothesis
`E.proper.Inner ∨ E.proper.SpectralInduction` and the hypothesis
`TripletDescentStatement`,
the last conclusion of `adelicProperComparison` identifies the invariant
proper term `E.proper.invariant` with
`∑ j, B.weight j * E.proper.endoscopic j`.

Unfold `difference` and `discreteDifference`. Rewrite the invariant trace
with `E.invariant_eq` and the proper invariant term with this identity,
and each stable trace with `E.stable_eq`. Distributing the weights over
the two summands and splitting the finite sum over `B.E V`, the common
weighted proper term occurs on both sides of the difference and cancels.
What remains is `discreteDifference`.

## The second equality

At the given set of places $V \supseteq$ `ram` and the test $f$ with
units outside $V$, `adelicDiscreteDecomposition` gives a `HasSum` of the
series defining `B.distribution f`, with value the finite sum over the
finset `B.E V` of the weighted transfers. So `B.distribution f` equals
this finite sum. Reindex it by the members of `B.E V` (`Finset.sum_attach`)
and, for each member `j`, replace the transfer by the stable discrete
trace of the chosen matching test `E.g j`, using the matching assertion
`E.matchesAt j` and, for `j ∈ B.E V`, the clause of the same theorem
equating the transfer with the stable trace of every matching test. This identifies
`discreteDifference` with `disc f - B.distribution f`. The right-hand side
involves neither the chosen matching tests nor the finite set $V$ beyond
the hypotheses on $f$.
