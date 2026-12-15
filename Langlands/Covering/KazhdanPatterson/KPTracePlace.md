# From summable comparisons to finite star comparisons

`KPTracePlace.PairedComparisonStatement` is an internal consequence of the finiteness theorem for summable comparisons and the local norm formula. It supplies the finite product hypothesis of `KPCompletionStarReduction` at one distinguished place.

## Data and normalization

A `KPTracePlace r n c` has rank $r+1$, positive covering degree $n$ and determinant parameter $c$. It contains a characteristic-zero nonarchimedean local field with a primitive $n$th root, a Hilbert pairing or its inverse, compatible central Steinberg kernel data, local splitting data and a faithful coefficient character. The linear representation is irreducible and square integrable with a scalar character trivial on $n$th roots. A `Term` is a genuine irreducible admissible covering representation with a unitary central character.

Choose Haar measure on the cover and match linear volumes to local sheets using `kpLocalSheetMeasure`. On the linear center use Haar measure and on the covering center use the measure from `kpRegularStarPullbackTest`. The lemma `diagonal` verifies the required torus formula from the Steinberg defects and skew symmetry. Thus every regular determinant-power supported covering test paired with its star pullback matches simultaneously for all open-kernel linear characters (`matches_star`).

`Comparison` requires the sum of the products of covering traces to converge to the product of the linear traces, each linear trace multiplied by $|n|^{r+1}$ divided by `kpCharacterLiftConstant`. This is required on all tuples of simultaneous matches. The index type of the sum is unrestricted.

## Proof

Take one comparison at the auxiliary places and one on the same places together with a distinguished place, indexed by `none`. At each auxiliary place all terms of both comparisons must share one central character. The terms at the distinguished place also share one central character.

`Comparison.discrete` factors the local constants out of the product and applies `kpDiscreteTraceFamily`. Both index types are finite and all local terms are square integrable modulo center. `rangeNorm` applies `kpStarTraceNorm` to the combined list at each auxiliary place. `Comparison.star` restricts each comparison to the star pairs and replaces the convergent sum with a finite sum. Splitting off the factor indexed by `none` in the second identity gives `HasKPStarTraceProducts` at the distinguished place. This implication uses both normalized comparisons as hypotheses.
