# Common full fixer reductions

`CommonModelStatement` asks for a `CommonModel` for two actual local
charts at a common rational position. It assumes the rank and prime bounds,
normalization by the same words in an ambient root system and realization
of the same descent data on the two charts. The fields may have different
characteristics and universes. In particular there is no identification of
the fields or their normalizer cocycles. The position condition uses the
root permutation and translation of `Transport`. The coordinate maps on
rational Lie vectors can be chosen independently.

At every such position there must be a single finite group acting on the
common grades, with a surjective reduction from each full fixer. The two
`Compact` structures require compactness, openness, open kernel and
equivariance for all rational depths. Their `Full` properties identify the
subgroups by the split Lie filtration and the rational character heights.
The range equalities in these structures supply the hypotheses of
`Chart.Coordinates.quotient` for identifying the two Lie quotients.

When every root value of the position has denominator prime to the residue
characteristic, the same group and actions must have a realization
`Residual.Grading`. This includes identification with the rational points
of the full fixed group. The two `NilpotentSupport` properties use the same
ambient Lie algebra. When the first chart torus contains a maximal split
torus over the first field, this grading must also satisfy `Grading.Split`.
The hypothesis describes containment on geometric points. The two charts
can be interchanged in the existence statement.

These requirements combine the split root filtration and the fixed-group
construction of Waldspurger, *Endoscopie et changement de caractéristique*,
§§2.1–2.3, 2.7–2.10, with the full quotient in *Changement de
caractéristique et intégrales orbitales pondérées*, §3.3. The common words
fix the split root vectors even on a subsystem, and the leading multipliers
determine the action on their reductions. Root values suffice in the
denominator condition because the only position dependence in the Lie
filtration is through the cuts $d-\alpha(v)$. The nilpotent-support
requirement is the toral-orbit version of the depth implication of the
first paper, Lemma 3.3, allowing conjugation over the separable closure.
These comparisons are combined in one existence statement to require
compatibility with exactly the same reductions.

`Compact.NilpotentSupport.raises` proves a consequence for either chart.
Given the finite-field raising statement, the prime and rank bounds and the
split comparison, apply `Grading.Split.raises` to the nilpotent reduction
supplied by the support property. Thus any rational lattice point of an
orbit of strictly greater toral depth has the common orbit property of
`FacetAdapted`.
