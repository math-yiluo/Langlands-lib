# From polynomial coordinates to the weighted deformation estimate

`LogChartsStatement` gives sufficient conditions for `WeightedDescent.Realizes`.
It separates the polynomial estimate from the geometric change of variables.
The sources are Arthur, *The local behaviour of weighted orbital integrals*,
§5, Lemmas 5.3–5.4 and the discussion on pp. 248–249, §6, (6.1)–(6.5),
pp. 250–254, and Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, II.1.2(3), pp. 187–189, II.1.5, pp. 194–196 and II.4.1(1),
p. 301.

## Polynomial integrals

`LogChart F D` describes a single integral over a compact subset of a finite
coordinate space over $F$ with additive Haar measure. The measurable bounded
test may include a domain indicator and a density. The vector polynomials
$P_\omega(b,x)$ use the sup norm. Coordinates can be padded with zeros to
give them a common size. The degree bound $D$ applies after substituting the
parameter $b$. The value is the integral of the test against a product of
signed or absolute logarithms of the norms. Arthur's expansion on p. 249
uses signed factors. The auxiliary estimate of II.1.2 uses absolute factors.

`LogChartBoundsStatement` asks for uniform bounds near a fixed $b$ where
every vector polynomial has a nonzero coordinate at some point of the compact
set. A fixed witnessing coordinate remains bounded away from zero there for
nearby parameters. Polynomial evaluation on a compact set is Lipschitz in
the parameters, as one can see by bounding sums and products inductively.
The ultrametric inequality then implies equality of the two norms or an upper
bound $B\|z-b\|$ on both. `LogChartEstimateStatement` asserts integrability
near $b$ and a bound $C\|z-b\|^e$ on the change in integral. These are the
hypotheses and intended application of `LogIntegralEstimateStatement`, with
$e$ depending only on $F$ and $D$.

## Application to the unit

`chartFunctions d D` uses parameter maps $b(a)$ satisfying
$\|b(a)-b(1)\|\le B d(a)$ near one. `WeightedDescent.InCharts` requires the
full deformation sum on each generator and at each ambient Levi to agree
in general position near one with a finite linear combination of these
integrals. The common degree bound may depend on the generator and Levi.
It also requires that the unshifted value be the limit in general position,
as in the definition on p. 196 of II.1.5.

The intended argument for `ChartRealizationStatement` extends the estimate
by linearity at fixed degree. The comparison sum tends to its own value at
one. `SeparatesConstants` guarantees the general position filter is nontrivial,
since otherwise the constant one and the zero function would agree there.
Uniqueness of limits thus identifies the comparison sum at one with the
unshifted value. The remaining inputs are `ParabolicRows` for the unit
specialization and membership of shifted generators in the geometric span.

The file states these implications. It does not construct the geometric
change of variables, prove that the remaining compact integrations and
coefficient corrections give such finite combinations, or establish the
parabolic descent formula for general tests. Those conditions must be
verified for the actual distributions.
