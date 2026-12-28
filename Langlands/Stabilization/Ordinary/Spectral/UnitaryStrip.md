# Passing from the invariant estimate to the discrete estimate

Arthur, *A stable trace formula I*, §3, (3.3) and Proposition 3.1 on pp. 37–38 concern the full invariant family. The expansion in (3.6) and (3.11)–(3.16), pp. 40 and 45–50, is implemented under operator and measure hypotheses in `UnitaryExpansion` and `UnitaryTuple`. This module derives a sufficient criterion to obtain the pointwise growth input of `DiscreteStrip`, toward Arthur, *A stable trace formula III*, §4, Lemma 4.1 on pp. 44–45.

## Proper contributions

Fix a test $f$ and a family $a(g)$ of transformed tests in one component. `UnitaryExpansion.ProperBounds` imposes two conditions on a supplied expansion at one radius. Both apply to bounded multiplier tests $g$ with positive support bound.

* For each proper inducing Levi, the ambient ordinary trace of $a(g)$ is almost everywhere the trace of $f$ times the Laplace transform of $g$ at some point of the given Hermitian strip. This is required with respect to the induced measure for that Levi. The point is allowed to depend on $g$ and the representation.
* For each proper weighted term, a real function $c_M$ on representations of $M$ is integrable after multiplication by the norm of the spectral coefficient, with respect to the spectral measure of $M$. Whenever $U>0$ bounds the transform on the strip, the invariant weighted character of $a(g)$ has modulus at most $c_M(\pi)U$ almost everywhere. This condition permits a majorant other than the modulus of a single character value at $f$.

`induced_mem` uses the branch comparison at $f$ to obtain integrability with respect to the induced measure. For the ambient Levi, `weightedTerm` reduces to the ordinary trace. Multiplication by the spectral coefficient brings the scalar rule into the form of `stripForms.integral_scalar`. `weighted_mem` uses `stripForms.integral` with the product of the coefficient norm and $c_M$. The existing integrability results for the expansion apply to the transformed terms. The estimates use the common strip and the stated bounds in addition. In each proof, scaling by Levi weights and finite summation preserve membership in `stripForms`.

## Diagonal and full invariant trace

`UnitaryTuple.StripComparison` requires these bounds componentwise after applying the test identifications of `InvariantTuple`. It also requires the level estimate and the diagonal trace identification `TraceAt` on each transformed test. `StripComparison.difference` sums over components and applies `UnitaryTuple.expansion` to place the difference between `I.atRadius` and `discreteAt` on the transformed tests in `stripForms`.

`pointwise_discrete` assumes the global multiplier `Estimate` on `I.atRadius` and, for each positive radius, a `UnitaryTuple` with this comparison at a common strip width. The expansion and the majorants can vary with the radius. `Estimate.pointwise` and `PointwiseEstimate.of_difference` give a pointwise estimate for `discreteAt`, keeping the growth rate and taking the maximum of the two strip widths. This deduction leaves the analytic estimates, the multiplier identities and the expansion hypotheses explicit. It does not prove the full invariant estimate or deduce a global tail estimate for the discrete trace.
