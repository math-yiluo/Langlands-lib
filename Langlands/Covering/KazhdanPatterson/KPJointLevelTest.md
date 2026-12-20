# Realizing an archimedean kernel with a finite level average

Let \(q\) assemble the pure archimedean subgroup and the finite adelic cover
into the full cover, and let \(d\) split off the real norm. For a continuous
compactly supported test \(\phi\) on the first subgroup and a compact open
subgroup \(L\) of the second, put \(b=1_L/\nu(L)\) with respect to finite
Haar measure \(\nu\). Write \(a\) for `jointCoverScale` with the chosen
split, quotient, archimedean and finite Haar measures.

`jointLevelTest` on the quotient by the split centre is
\[
  (a\,|\ker q|)^{-1}\,
  \operatorname{kpTraceNormalizedSplit}(d,\alpha,n,
     \operatorname{fiberSum}_q(\phi,b)).
\]
The kernel is finite by `coverAssembly_finite_ker`. The finite fiber sum
and split average preserve continuity and compact support by the lemmas
in `KPSectionFiberSum` and `KPTraceNormalizedTensor`.

`jointLevelTest_integral` proves that integrating this test in the quotient
action on the automorphic space gives the archimedean integrated action
followed by the normalized finite average. In the proof,
`kpTraceSplitOperator.full` converts the split average to a full integral,
including the change of Haar measure and the inverse degree. The identity
`fiberSum_integral` converts the latter to the iterated action with a factor
of the kernel cardinality divided by the product Haar scale. The prefactor
in the definition cancels all these constants. This identity holds on the
whole space, so applying it to a genuine discrete input gives the operator
in `KPJointCoverAverage`.
