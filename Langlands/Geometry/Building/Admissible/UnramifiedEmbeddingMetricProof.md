# Proof of `UnramifiedEmbeddingMetricStatement`

This module proves
`Langlands.Geometry.Building.UnramifiedEmbeddingMetricStatement` at every
universe `u`:

```
theorem Langlands.Geometry.Building.unramifiedEmbeddingMetric :
    UnramifiedEmbeddingMetricStatement.{u}
```

It combines `unramifiedEmbeddingMetric_of_adaptedEmbedding`, which derives the
statement from `UnramifiedAdaptedEmbeddingStatement`, with the theorem
`unramifiedAdaptedEmbedding` proving that statement.

## Setting

Let `K = inertiaFixedField F`, let `f : G → H` be a closed immersion over `K`
with building data `B` for `G` and `C` for `H`, and let `aG : A → G` be the
split component of `G`. The enlarged building of `H` carries a metric with
`C.IsEnlargedRootMetric`. The theorem
`MaximalUnramified.BuildingData.completeSpace_and_npc_of_isEnlargedRootMetric`
shows that this metric is complete and nonpositively curved.

## The adapted locus

For each source point `x`, the theorem
`MaximalUnramified.BuildingData.closed_geodesic_adaptedPair` shows that the
locus `{y | IsAdaptedPair B C f aG x y}` is closed and contains the geodesics
between its points. This is the first conclusion of the statement.

## Independence of the evaluation point

`MaximalUnramified.BuildingData.dist_apply_eq_of_isAdmissibleEnlargedMap`
shows that for two admissible maps `θ`, `ψ` the distance `dist (θ x) (ψ x)`
does not depend on the source point `x`.

The proof takes two source points `x` and `x'`.
`MaximalUnramified.commonApartments` gives a group element `g` and points `p`,
`q` of the enlarged apartment whose images under the translated apartment map
of `g` are `x` and `x'`. The displacement `q - p` is the image of a real
cocharacter `w` of the maximal split torus `S` of `B`, by the surjectivity
theorem `IntegerValuationBuildingData.enlargedTranslation_surjective`. The
conjugate `g S g⁻¹`, composed with `f`, is a split subtorus of `H`.

The apartment clause of an admissible map `θ` gives an element `h` of the
rational points of `H`, a torus map `φ` from `S` to the maximal split torus of
`C`, and a chart map `α` from the enlarged source apartment to the enlarged
target apartment. The translated apartment map of `h` sends `α p` to `θ x` and
`α q` to `θ x'`, and `α` satisfies `α (p + v) = α p + φ_* v` for every real
cocharacter `v` of `S`. Hence `θ x` lies in the locus of target charts whose
torus contains this split subtorus. By
`MaximalUnramified.BuildingData.enlargedTorusTranslate_chart`, translating
`θ x` by `w` within that locus can be computed in this chart. The translate is
the image under the translated apartment map of `h` of `α p + φ_* w`. The
source displacement gives `p + w = q`, so the equivariance of `α` gives
`α p + φ_* w = α (p + w) = α q`. Therefore the translate is `θ x'`. The same
holds for `ψ`.
The torus translation by `w` is an isometry of the locus
(`MaximalUnramified.BuildingData.isometry_enlargedTorusTranslate`), so
`dist (θ x') (ψ x') = dist (θ x) (ψ x)`.

## The metric on admissible maps

`unramifiedEmbeddingMetric_of_adaptedEmbedding` fixes the source point `x₀`,
the image under the translated apartment map of `1` of an arbitrary point of
the enlarged apartment, and evaluates admissible maps at `x₀`. By the
correspondence in `UnramifiedAdaptedEmbeddingStatement`, every value `θ x₀` is
adapted to `x₀`. Each adapted point is the value of exactly one admissible map.
Therefore evaluation at `x₀` is injective, with image the adapted locus of
`x₀`. The metric on admissible maps is the metric induced by this injection
(`MetricSpace.induced`), so evaluation is an isometry onto the adapted locus.

- *Completeness.* In the statement, `CompleteSpace E` is elaborated with the
  uniform structure that `E` inherits as a subtype of the function space
  `B.EnlargedBuilding → B'.EnlargedBuilding`, that is, the uniformity of
  pointwise convergence. It does not use the uniformity of the chosen metric.
  The private lemma `isUniformInducing_eval_of_dist_eq` shows that, because
  pointwise distances do not depend on the point, evaluation at `x₀` is
  uniform inducing for this uniformity. In particular it coincides with the
  uniformity of the induced metric. A uniform inducing map gives a complete
  space when its image is complete (`completeSpace_iff_isComplete_range`), and
  the adapted locus is a closed subset of a complete space.
- *Nonpositive curvature.* For two admissible maps, the target space has a
  geodesic between their values (`isGeodesicSpace_of_complete_npc`). Its
  midpoint lies in the adapted locus because the locus contains geodesics. It
  is therefore the value of an admissible map `ρ`. The midpoint inequality for
  `ρ` is the midpoint inequality of a geodesic midpoint in a nonpositively
  curved space (`IsGeodesic.isNPCMidpoint`).
- *Evaluation formula.* The distance of two admissible maps is the distance of
  their values at `x₀` by construction. The independence theorem above gives
  the same value at every source point.

## Relation to the source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`,
Lemma 14.5.6, printed pp. 501–502 (PDF pp. 532–533), and Proposition 14.7.1,
printed pp. 504–505 (PDF pp. 535–536). The proof follows the metric part of
Proposition 14.7.1. Evaluation at a point identifies the embeddings with the
adapted locus of Lemma 14.5.6 through Propositions 14.6.1 and 14.6.2. The
locus is closed and convex, so it inherits completeness and nonpositive
curvature. Independence of the evaluation point uses a common apartment of
the two source points and the isometric translation of the split-torus locus
in the target. The book's convexity is replaced by containment of geodesics
together with the existence of geodesics in the complete nonpositively curved
target. This also covers an empty set of embeddings.
