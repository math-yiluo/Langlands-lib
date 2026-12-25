# Proof of the orbital density estimate and extension

`orbitalDensity` proves `OrbitalDensityStatement` for measurable $p:Q\to X$
with $w$ integrable on every $p^{-1}(K)$ for compact $K\subset X$. This is the
analytic implication of the measure description in Arthur, *The local
behaviour of weighted orbital integrals*, Corollary 6.2, pp. 255–256, as used
for continuity in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, V.1.3, p. 474. It does not prove that measure description.

For a compact test $f$, restrict to the preimage of its closed support.
There $f\circ p$ is bounded and measurable, so its product with $w$ is
integrable. The product vanishes off that preimage. Additivity and scalar
linearity now follow from the integral identities. For any compact $K$
containing the support and bound $B$ on $K$, apply the norm inequality for
the integral on $p^{-1}(K)$ with majorant $|w| B$.

`continuous_of_orbital_bound` takes $K$ to be the inverse chart image of
a compact subset of the chart target. The order zero derivative seminorm
bounds all the values on $K$. Thus the compact estimate supplies the local
`IsDistribution` condition with order zero. By `IsDistribution.chartCLM`
all chart restrictions are continuous. `continuous_of_orbital_distribution`
uses the topology induced by the linear form itself as one of the locally
convex topologies defining `testTopology`, giving continuity on the manifold.

`exists_orbitalCutoff` puts a compact set of heights inside the interior of
a compact neighborhood and uses the smooth separation lemma on manifolds.
For the singleton $\{a\}$ this gives a test $b$ equal to one near $a$.
Compose $J$ with the continuous $b$-coordinate of `cutoffFamily`. Since
$H(p(q))=a$ almost everywhere, multiplication by $b\circ H$ leaves the
integrand unchanged almost everywhere. This proves absolute convergence and
the extension formula. With an arbitrary height test $c$ the same calculation
extracts the scalar $c(a)$ from the integral.
