# Successive integrability of the intermediate Levi weights

`Langlands.Endoscopy.Weighted.Unramified.orbitIntegrability` proves
[`OrbitIntegrabilityStatement`](OrbitIntegrability.md). It derives the
individual integrability hypothesis of the [orbit reduction](OrbitDeformation.md)
from `LeviData.HasCoordinates`. The argument is local to one orbit chart.

## A finite expansion on the support

Fix the length $k$. Remove the `none` entries of each tuple
$p:\mathrm{Fin}\,k\to\mathrm{Option}\,\Omega$. The induction in `drop_padding`
keeps the order and multiplicity of the remaining entries. Since each
removed factor is one, the padded weight equals `OrbitChart.product` for
the shorter tuple. This also works when there are no remaining entries.
In characteristic zero, the product assertion of
[`OrbitDeformationStatement`](OrbitDeformation.md) gives successive
integrability near one in general position for every such tuple. There are
only finitely many $p$, so their neighborhoods have a common refinement
independent of the weight and the coefficients.

At a point $b$ in this neighborhood, write $T$ for the pulled-back test.
The expansion of $w$ on $T\ne 0$ gives

$$
  T w = \sum_p c_p\, (T\,\mathrm{padded}_p)
$$

almost everywhere successively in $y,x,n$, since both sides vanish when
$T=0$. The lemma `sum_step` transfers integrability across such an almost
everywhere identity and gives the corresponding identity of integrals by
linearity. Apply it first in $n$ for almost every $y$ and almost every
$x$, then in $x$ for almost every $y$, and finally in $y$. At each step,
finiteness allows all the required almost everywhere hypotheses to hold
simultaneously. This proves `expansionIntegral` without interchanging the
order of integration or bounding $c_p$ as $b$ varies.

## The signed sum

[`intermediateExpansion`](IntermediateExpansionProof.md) gives an expansion
of each original weight with length $\dim\mathrm{relativeSpace}(\Phi,L)$.
In characteristic zero, apply `expansionIntegral` at this length for each
$L$ and intersect the resulting neighborhoods over the finite set of Levi
centers. This gives the first conclusion of `chartReduction`. The second
follows by applying `OrbitReductionStatement` with this integrability and
the original `HasCoordinates` hypothesis. The coefficients used above
for a single $b$ only establish integrability. The reduction uses the
original common coordinates to obtain generic equality with a member of
the complex span of `radicalTerms` at the original degree bound $D$.
