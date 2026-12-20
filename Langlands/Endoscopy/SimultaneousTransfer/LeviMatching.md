# The same transfer at a shared Levi

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.2.1 p. 28, I.2.4 pp. 34–35, I.3.1 pp. 56–57, I.3.3 p. 60,
I.3.4 pp. 62–63 and I.4.11 pp. 95–96
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`),
use the auxiliary data induced on an endoscopic Levi. In the extended
transfer of I.4.11 the coordinate there is the transfer of a single source
constant term. Here both occurrences use the same normalized Levi chart.
The source and auxiliary test formulas use [ParabolicIntegral](ParabolicIntegral.md)
with the normalization of Waldspurger, *La formule des traces locale tordue*,
§5.4 p. 125 (`waldspurger-2012-formule-traces-locale-tordue`, PDF SHA-256
`1b9968515769449494c58d418cd3ddf79bbeed48f2b8b4ff02d2de8d81abc89d`).

## Compatibility of the data

Fix [Levi coordinates](LeviCoordinates.md) on the source, an
[auxiliary Levi](AuxiliaryLevi.md) on the target and [matching rows](MatchingRows.md)
on both sides of restriction. Write $j$ for the source inclusion and $j_1$
for the upstairs target inclusion. `ExtendsPair` relates a Levi matching
pair to its image under $(j_1,j)$. `Compatible` requires four inputs.

1. The descended twist determinants coincide.
2. For every [common row](RegularDetection.md) there is a strongly regular
   geometric source point in the Levi whose class is Galois invariant.
   Its image is strongly regular, and the two points are related by the
   respective norm charts to the two projected row indices. Existence of
   rational matches is not assumed.
3. The [bifactors](Bifactor.md) agree on every two pairs related by the
   inclusions to ambient matching pairs.
4. If there is any pair in this common domain, the absolute factors agree
   at one such pair.

These are hypotheses on the given norm charts, factor data and choices
of normalization. Their verification for the charts of a particular
endoscopic datum is a separate geometric problem.

## Comparison proved on each row

`Compatible.agree` cancels the value at the normalization pair in the two
ratio identities. `Compatible.classes` identifies both loci with the
[rational fibers](LeviFibers.md) of the geometric points using
`NormClassStatement`, then applies `LeviClassDescentStatement`. The
transversal equivalence supplies, for each Levi representative $x$, a
conjugator $g$ with $y=g^{-1}j(x)g$ the corresponding ambient representative.

Let $a_G(y)$ and $a_M(x)$ denote the coefficients including the square
root of the absolute twist determinant and the inverse component index.
`Compatible.weight` uses the [index identities](OrbitWeights.md), factor
agreement and the character law to obtain

$$
 a_M(x)=a_G(y)\omega(g)^{-1}.
$$

With the source constant term $c$, the normalized evaluation at $y$ is
$\omega(g)^{-1}$ times the evaluation at $x$ after $c$. This uses the
orbital character law and discriminant invariance under conjugation.
`reindex` sends the basis vector at $y$ to $\omega(g)^{-1}$ times the one
at $x$, and all indices outside the chosen ambient transversal to zero.
It proves the coefficient identity by reindexing a finite sum of singleton
vectors. The support argument also covers zero coefficients and empty sums.

`Compatible.sourceRow` packages the comparison for one prescribed common row.
`Compatible.restricts` combines this result with the stable restriction
formula at $j_1$ and detection on the common rows from `StableLocalStatement`
and `CommonDensityStatement`. It proves [Matching.Restricts](RowRestriction.md)
for any two quotient maps with the indicated source and stable evaluations,
assuming the listed geometric, measure and analytic inputs.

## Two occurrences

`Occurrence` records an ambient chart, its measures, convergent orbital
forms, factors and transversals, and the compatible auxiliary Levi and
normalization for one fixed Levi chart. `SharedLeviStatement` uses local
characteristic zero, convergence, compatible measures, the central and
torus measure laws on the Levi target, and the hypotheses of
[SourceRestriction.descent](SourceRestriction.md),
[StableRestriction.descent](StableRestriction.md), `Compatible.restricts`
and `RowRestrictionStatement`. It asks for one source restriction $c$ and
two stable restrictions $b,b'$ with the regular evaluation and test integral
formulas and both row comparisons. For any ambient transfers $U,U'$ and
Levi transfer $Z$ it requires

$$
 b\circ U=Z\circ c=b'\circ U'.
$$

The statement includes proper Levis and also allows the full Levi. It does
not assert existence of the three transfers or supply the changes of
auxiliary data and automorphisms for arbitrary choices of identification.
