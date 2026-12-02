# The evaluation metric on admissible embeddings over the unramified field

Let `F` be a nonarchimedean local field, `K = inertiaFixedField F`, and
`f : G → H` a closed immersion of connected reductive groups over `K`
with building data `B`, `B'` for the normalized valuation of `K`. Let
`aG : A_G → G` be the split component of `G`.

The metric input `MaximalUnramified.BuildingData.IsEnlargedRootMetric B'`
specifies the distance on the actual enlarged building of `H`. Its
reduced component is `B'.invariantRootDistance`, the distance given on
apartments by the square root of the sum of squared relative-root
evaluations. The central component has the Euclidean metric transported
by any real linear isomorphism to a finite-dimensional Euclidean space.
The enlarged distance is the Euclidean product of these distances, as
in KP §4.3.5. The hypothesis can be met. The Library theorems
`IntegerValuationBuildingData.exists_retractionDistance`,
`IntegerValuationBuildingData.exists_metric_of_retractionDistance` and
`MaximalUnramified.BuildingData.eq_invariantRootDistance_of_invariant`
give a complete nonpositively curved metric on the reduced building
whose distance is `invariantRootDistance`. The central factor
`Hom(X^*_K(H), ℝ)` is finite-dimensional.

`UnramifiedEmbeddingMetricStatement` gives two conclusions.

1. For each `x̃`, the locus of `ỹ` with `IsAdaptedPair B B' f aG x̃ ỹ`
   is closed and contains every geodesic between two of its points
   (KP Lemma 14.5.6). With a point of the locus this gives convexity
   in the sense of the corrected Definition 1.1.12.
2. The subtype of functions satisfying `IsAdmissibleEnlargedMap B B' f`
   admits a complete nonpositively curved metric. The distance between
   any two functions in that subtype is the distance between their
   values at any `x̃` in the same source building (KP Proposition
   14.7.1). This equation includes independence of the evaluation point.

KP obtains the first clause through the split-torus locus and the
apartment translation and stabilizer conditions of adaptedness. For the
second clause, any two source points lie in a common apartment and
translation by their displacement is isometric on the split-torus
locus containing both images. Evaluation identifies the embeddings
with the adapted locus by the enlarged correspondence of Propositions
14.6.1 and 14.6.2. The closed locus contains the midpoint of each pair
of its points and inherits completeness and nonpositive curvature
from the target metric. The metric assertions also apply to an empty
space of embeddings, since the midpoint condition and the evaluation
equations quantify over pairs of embeddings. The coefficient action
in Proposition 14.7.1 concerns the case in which the groups and the
homomorphism descend to `F`.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
Lemma 14.5.6, printed pp. 501–502 (PDF pp. 532–533), and Proposition
14.7.1, printed pp. 504–505 (PDF pp. 535–536). Sections 4.2 and 4.3.5
give the reduced metric and enlargement. The corrections of
1 November 2024, `kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`,
make nonemptiness explicit in Definition 1.1.12 (PDF p. 1) and add
invariance to Proposition 4.2.1 (PDF pp. 28–29).
