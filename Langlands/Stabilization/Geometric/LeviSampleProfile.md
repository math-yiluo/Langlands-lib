# Local volume profiles on regular stable classes

`LeviSampleProfileStatement` derives a choice of local volume factors
for the comparison in Arthur, *A stable trace formula I. General
expansions*, §1, pp. 16–22, (1.4), (1.6) and (1.7). It uses the regular
stable classes of the source and target of a Levi induction.

The hypotheses include `LeviVolumeProfileStatement` with all its inputs
for orbit matching, alignment and measure existence, and
`LeviPlaceSampleStatement` with all its inputs for orbit products,
parabolic products, volume and modulus. The full
`UnipotentRadicalCellsStatement` is required. Take a `PlaceIntegral` $D$,
a regular normalization of each distribution basis, and Haar families
$P,Q$ satisfying `MatchesBasis` for the corresponding bases. Let the
source and target classes $\delta,\epsilon$ satisfy `MeetsAmbient`.

A `SampleProfile` consists of common nonzero complex ratios $\alpha,\beta$
and an array $f(b,s)$ of nonnegative real numbers, one for each ordinary
orbit $b$ of $\delta$ and each target place $s$. For every $b$ one must
be able to choose a target orbit of $\epsilon$, a source component and
lift, and quotient measures on the lift and its Levi image with the
following properties.

* The measures give the specified `PairedRatios` for the two orbits and
  satisfy `At` for $P,Q$ respectively.
* The row $f(b,\cdot)$ satisfies `Samples` for this lift, using the two
  Haar families and $D$.

There exists such a profile. In every such profile all entries are
positive and the products $q(b)=\prod_s f(b,s)$ form a `VolumeProfile`
for the integration determined by $D$, with the same $\alpha,\beta$.
