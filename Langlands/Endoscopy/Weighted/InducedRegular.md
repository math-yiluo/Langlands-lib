# Regular data from matching diagrams and unit integrals

`Unramified.InducedRegularStatement` relates the regular scalar sums to
weighted forms in three steps. The hypotheses specify the matching
points, the scalar integral presentations and the proper endoscopic
parameters. The assertions give the row in Levi coordinates, the finite
central sums and the resulting `RegularData` with the original scalar
sums.

## Matching representatives

`LeviMatching` uses a twisted space for the Levi $M$ with an injective,
conjugation-equivariant inclusion into the ambient twisted space. The
source index selects a rational Levi orbit representative and separates
those orbits. The target index selects a point in the other twisted
space. On the larger Levi-regular set the coefficients are given by
`UnramifiedCoefficient`. `rows` restricts these rows to the specified
ambient-regular subset.

For a row $j$, `Presents` asks that diagrams give points in the matching
locus and that the representatives of `RegularSummands` come from the
indicated indices $i(r)$ with diagrams. It identifies the connected
subgroups under the inclusion of $M$ and specifies the factor as the
adjoint factor times the ratio of the two character lifts.
`DiagramRowStatement` asserts that the restriction still gives transfer,
that $i$ is injective with image precisely the support of the row, and
that the row is `leviRow` when the common scale is $\sqrt d$. Its
coefficient at $i(r)$ is
$$
 \frac{\sqrt d\,\Delta_r}{[M\cap Z_G(\delta_r):H_r]}.
$$
Here $H_r$ denotes the given connected subgroup in ambient coordinates.
Separation of representatives gives injectivity. Coverage of the matching
locus and separation by source indices give surjectivity onto the support
since nonzero entries are precisely the pairs admitting diagrams. The
inclusion carries the full Levi centralizer onto the intersection in the
denominator by equivariance and injectivity. Relative indices are
unchanged by mapping both subgroups under this inclusion.

## Auxiliary averages

`OrbitalTopology` records the topological conditions of `UnitSpanStatement`.
`Auxiliary.RegularAverage` presents the raw scalar $z$ at a node by
$$
 z=\int_C \chi(c)^{-1} f(c)\,dc.
$$
The function $f$ is compactly supported and constant on cosets of the
specified compact open subgroup of $C$. At each $c$ the pair consisting
of the translated auxiliary lift and $f(c)$ belongs to the complex span
of regular integral presentations from `UnitEvaluation`.
`RegularAverageStatement` asserts existence of finitely many disjoint
cosets resolving that evaluation, with $z$ equal to the sum of the
corresponding character-weighted ordinary terms. Indeed, the regular
presentations identify the ordinary value at each translate with $f(c)$.
The open cosets cover the compact support and distinct cosets are
disjoint. Each has volume one and the character is unramified.

## Passage to the two forms

`InducedRegular` is over a nonarchimedean local field $F$. It uses the
centralizer of the split subgroup for $M$ and assumes commutativity of
the full centralizers of the chosen representatives and containment of
the split subgroup in them. The moving matrix has finite order, size
at most the dimension parameter of `ExponentialBound` and nonzero
$\det(1-\theta)$. The scale is the square root of its normalized absolute
value. The transferred scalar integrals have regular presentations at
the specified points and connected subgroups. The stable summands use a
common `StableTower` with the raw values just described. `distributionTower`
uses the same children, dimension decrease and reciprocal indices on
forms.

`InducedComparisonStatement` asserts in characteristic zero that every
member of the given family has the intermediate comparisons needed for
`toRegular`. The order conditions come from `MovingOrderStatement` and
the regular integral values from `UnitSpanStatement`. The resulting
endoscopic and transferred forms at each regular evaluation equal their
respective scalar sums. The original `RegularSupportIdentity` is
equivalent to `RegularData.OnRegular` on these data. This comparison
leaves the scalar identity itself as a separate result. It requires
realizations of the diagram and integral presentations and of the
scalar tower for the intended induced family. In particular the
unramified character choices in the diagrams and integrals and the
geometric identification of the torus measures must be made consistently
in the application.

The comparison is derived from C. Mœglin and J.-L. Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1 (2016),
I.2.4 pp. 34–35, I.6.1 p. 157, I.6.3 pp. 159–160 and II.4.1–4 pp. 300–304
(`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`),
and J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*
(2009), §§2.4, 2.7–8, 3.3–5 pp. 124, 126–128, 137–139
(`waldspurger-2009-twisted-weighted-fl`, SHA-256
`dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`).
