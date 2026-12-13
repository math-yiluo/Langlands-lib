# Geometric weights on a regular stable fibre

`SimilitudeGeometricWeights` isolates the arithmetic step of Clozel, *The fundamental lemma for stable base change*, Duke Math. J. 61 (1990), (6.14), (6.17) and (6.22), pp. 288–291. It takes the class count and the obstruction variation from `SimilitudeNormFibreCohomology` as hypotheses for one rational parameter $g$ and an integer $d$ equal to the localization kernel order.

`SimilitudeFibreWeight` expresses each side separately for an arbitrary common volume on that side. The statement applies to arbitrary tests on the norm-one groups with contributing rational classes and finite stable orbital sums. For each trace index over $g$, its orbital quotient measure must equal the corresponding one for the stable sum, and its rational quotient must have the common volume $V$. If $n$ and $l$ are both even, the twisted orbital value is assumed constant on points of this fibre that are locally twisted conjugate everywhere away from the stabilizing place.

The two trace sums restricted to $g$ then equal the respective unrestricted stable orbital sums times
$$
d\,V_{\mathrm{real}} \quad\text{and}\quad d\,V_{\mathrm{real}}/\gcd(2,n,l).
$$
Here $V_{\mathrm{real}}$ is `V.toReal`. These factors are the two scalar weights of `SimilitudeWeightedGeometricFibre`. The claim concerns the weighted equalities alone. Constructing the measures, checking the common volume and proving the required constancy are separate mathematical steps.
