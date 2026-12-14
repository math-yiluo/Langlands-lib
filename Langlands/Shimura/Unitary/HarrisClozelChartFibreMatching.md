# Stable chart sums and exact norm fibres

`IsChartOrbitalMatch` is the equality of the two unsigned stable orbital
sums at one unitary point, with fixed ambient measures. It quantifies over
representatives, orbital measures and a common tangent volume giving the
centralizer measures at the representatives. `isChartOrbitalMatch_of_regular`
extracts this equality from `UnitaryRegularStableMatching` at a regular
point for right invariant Haar measures assigning volume one to the levels.
It uses the equality of sums with all signs one.

## Normalization

`exists_fibreNormalization` is a group argument derived from
`fibreCentralizerConjEquiv`. Suppose the twist is involutive, the unitary
inclusion $j$ embeds onto the fixed points and the commutant of $j(γ)$ in
the linear group is commutative. Start with a right invariant Haar measure
on the twisted centralizer of $y$ with norm $j(γ)$. Map it to the ordinary
centralizer of $γ$ by the fibre isomorphism $a$ for conjugator $1$. Choose
a normalization realizing this image measure.

For an ordinary point $x$ with $j(x)=g^{-1}j(γ)g$, let $b$ be the fibre
isomorphism for $g$. Then $b\circ a^{-1}$ acts in the chart by conjugation
by $g^{-1}$. On the twisted side all centralizers in the exact fibre are
equal. Take $b$ to be the identity on the common subgroup, so that
$b\circ a^{-1}$ acts by the chart inclusion. In both cases the transport
hypothesis for the normalization identifies the new measure with the
pushforward along $b$. `exists_chartFibreVolume` applies this result to
the reference volumes and transport theorems of `HarrisClozelChartVolume`
at a regular semisimple point.

## Comparison

`isStableFibreMatching_of_chart` assumes local compactness and second
countability, continuity of the twist, right invariant ambient Haar measures
and the preceding group hypotheses. Apply the chart identity to the
representatives from `HarrisClozelChartRepresentatives` and the systems
from `HarrisClozelChartOrbitalMeasures` for the volume just obtained.
Uniqueness of associated Haar measures identifies the centralizer measures
at every representative. Uniqueness of compatible quotient measures then
identifies the summands with those of `IsStableFibreMatching`.
