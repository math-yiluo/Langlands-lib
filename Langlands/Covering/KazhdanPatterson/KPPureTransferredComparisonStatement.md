# Mixed trace comparison on pure archimedean tests

`KPPureTransferredComparisonStatement` is an internal sufficient condition
for `KPInvariantSpectralExpansionStatement`. The comparison is stated here
as a hypothesis. The module proves the implication from that hypothesis.

## Statement

Use a number field with compact additive adele quotient, a positive cover
degree $n$ with a primitive root of unity, rank $r+1$ with $r>0$, a cocycle
parameter satisfying `KPMezoAssumptionOne`, and trace cover data. Fix the
continuous ring identifications of the finite completions and their inverses
as in `KPCorrelationComparisonStatement`, compatible with the base field.
For each nonzero finite right invariant quotient measure, impose the
following for all sufficiently large finite exceptional sets $V$.

Take tame places and uniformizers off $V$, local splitting data with the
specified homeomorphisms and Haar measures over $V$, and an orthogonal family
of irreducible subrepresentations spanning the discrete part after closure.
There must be real labels $d$ for ordinary cuspidal indices and $\delta$ for
covered submodules, with `TraceCentralLabels` for $\delta$. Fix any real
label $t$, anti-genuine finite tests on the cover at $V$, corresponding
ordinary tests with `KPLinearOrbitalMatch`, and nonnegative measure ratios
as in the statement. Write $P(s,k)$ for `KPMixedBlockIdentity` between the
restricted ordinary word trace with infinite kernel $k$ and the covered
word trace with infinite kernel $s$, at label $t$ and scale
`kpOrbitalWordScale`. This includes proper block and diffuse corrections.

* Each `KPArchPureKernel` $s$ must admit an ordinary smooth compact kernel
  $k$ with $P(s,k)$.
* For each spherical cuspidal index $i$ with $d(i)=t$, there must be a
  `KPNormalizedArchTrace` $\varphi$ such that every pure $s$ admits a $k$
  with $P(s,k)$ and ordinary infinite trace at $i$ equal to $\varphi(s)$.
  The functional is a finite linear combination of irreducible unitary
  traces with total coefficient one. It is fixed as $s$ varies. The kernel
  $k$ may depend on $i$.

## Proof of sufficiency

The argument adapts `KPCorrelationComparisonStatement` and
`KPApproximateTransferredComparisonStatement` to pure tensors.
`KPPureTransferredComparisonStatement.comparison` takes the first clause,
chooses finite orbital matches and applies `KPMixedBlockIdentity.discrete`
to the two atomic word traces. The resulting `KPPureBlockComparison` gives
the genuine block induction by pure positive detection.

For the character comparison fix a spherical cuspidal index and a finite
test. At each label choose the functional from the second clause when the
label agrees with the index. Otherwise the first clause suffices and the
ordinary index's own character is a normalized auxiliary functional.
Remove diffuse contributions **before** adding any kernels. This allows the
place witnessing diffuseness to vary among the pure tests. Both traces are
additive by linearity of integrated operators and trace class, including for
finite linear combinations of characters. `KPGenuineBlockIdentity.of_pure`
uses this additivity, the linear word maps and `kpArchTensorSpace.add_induction`
to extend the discrete comparison with its trace constraint to finite sums.

Apply `KPNormalizedArchTrace.tensor_approximate` to the archimedean traces
on the lift fibre and the auxiliary functional. The autocorrelations of the
resulting finite sums lie in the tensor span by
`kpArchTensorSpace.correlation_mem`. Comparison on these kernels, properness
from block induction and separation of the signed word moments give the
fibre trace approximation. A finite test supplied by
`KPFibreTraceApproximation.integral_product` gives the domination needed to
remove the archimedean multipliers. Uniqueness of finite isotypic components
identifies the local character values for any admissible realizations.
This yields `KPSeparateCharacterComparisonStatement`. Finally
`kpInvariantSpectralExpansion_of_separateCharacterComparison` assembles the
simultaneous spherical expansions.
