# Absolute characters and Haar measures of paired cameral tori

Ngô Bảo Châu, [*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7), §§1.4.3–5, pp. 13–14, describes the torus over the regular locus using a geometric pointing. The paragraph between Lemma 1.12.6 and Theorem 1.12.7, p. 25, transports Haar measures via an isogeny of the two twisted tori. Halleck-Dubé, [*The weighted fundamental lemma for non-split groups*](https://arxiv.org/abs/2611.26750v1), Remark 17.7, p. 173, uses this convention for regular centralizers. The statements here concern the tori given by the cameral construction. Applying them to regular centralizers of Lie algebra elements requires the identification of those centralizers with the cameral tori.

## Simultaneous coordinates

Let $S$ be a scheme over a field $k$. Use two Cartan twists $M,N$ with a common outer torsor on $S$, their Weyl actions, a field point $r:\operatorname{Spec}F\to S$ and parameters $c,d$ above it. Write $J,K$ for the corresponding [cameral tori](../CameralTorus.md). A [lattice chart](../CameralLattice.md) at a geometric pointing over $c$ is abbreviated `chartAt`. In particular, it supplies integral coordinates for the characters over a separable closure of $F$.

For a Cartan isomorphism $g$, `PairedCharts g J K` consists of a frame and a lift $x$ above $c$, a proof that $g(x)$ lies above $d$, and charts on both sides using this same frame and these lifts. When the square of covers commutes and $d=h(c)$ for the corresponding base isomorphism $h$, `pairedChartsOfLift` constructs these data using [transport of lifts](CameralLifts.md) and the two charts.

The module proves two identities used in the comparison.

* `chartAt_change` applies the translation formula on characters after substituting the [translated pointing](../PointedTranslation.md). The new chart is the old one precomposed with the action of the semidirect product label.
* `chartAt_monodromy` identifies the Galois action in the chart with `weylLift` applied to the [pointed monodromy](../PointedMonodromy.md). Evaluating the Galois identity on one character and composing with the inverse chart gives the equality of linear maps.

`CameralCharactersStatement` assumes [good residue characteristic](PairedCharacteristic.md) over $k$, compatible outer actions, a [paired comparison](ToralDescent.md) $(g,h)$ and regularity of $c$. For $d=h(c)$ it asserts existence of simultaneous charts and [Galois compatibility](TorusRealization.md) of the rational character pullback in every such pair of charts.

## Measures

Now let $F$ be a nonarchimedean local field. Affineness of the two groups follows from the field torus criterion and multiplicative type, as proved in `cameral_isAffine`. Use the canonical topology on rational points and the Borel measurable space. The lemma `residueChar_of_fieldPoint` proves that $F$ has residue characteristic $\operatorname{char}k$ when this latter number is prime. The number vanishes in $F$ via the field point, hence in its valuation ring by injectivity and then in the residue field by reduction. The residue characteristic divides that prime and differs from one.

`CameralHaar` means that some simultaneous charts witness [compatible Haar measures](TorusHaar.md). The witnesses for that compatibility include an integral multiple of rational character pullback with multiplier prime to the residue characteristic. The measures match on a compact open subgroup where the induced map on rational points is an isomorphism onto an open subgroup.

With the same comparison and regularity assumptions as for characters, `CameralHaarStatement` asserts that either Haar measure determines its partner uniquely. It also asserts that the relation is equivalent to compatibility in every fixed simultaneous chart, and may be tested using any group morphism representing the given pullback with a prime-to-residue-characteristic multiplier. The statement does not fix the masses of both maximal compact subgroups.
