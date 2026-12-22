# Ambient conjugation on the Lie algebra of a covering Levi

The [root comparison for a covering Levi](../DiagramLeviRoots.md) requires every symmetric root to lift.
The [full root cover](../DiagramLieAmbient.md) lifts every root.

For a `LiePinnedCover` write $d$ for its rational differential into the ambient group. Its `rationalImage` is the image of the covering subgroup's **rational points**. By naturality of the adjoint action and injectivity of $d$, two rational Lie vectors are conjugate under the covering subgroup over the ground field exactly when their images are conjugate by `rationalImage`.

Suppose a `Face` exhibits the subgroup as the preimage of the ambient centralizer. For the pinned matching and integral data of [`DiagramLieCoverIntegral`](DiagramLieCoverIntegral.md), `differential_leviTorusConjugation` proves
$$
d(e_g Y)=\operatorname{Ad}(g)d(Y)
$$
for every integral ambient torus point $g$. Extend both sides to the geometric field, commute extension with the differential, and use `extend_leviCoverTorusConjugation` to replace $e_g$ by conjugation by a lift matching the Levi roots. The [face realization](../LiePinnedCoverAction.md) intertwines that action with the ambient action. Injectivity of extension descends the equality.

Consequently an ambient conjugation relation between $d(Y)$ and $d(Y')$ determines $Y'$ uniquely. Under this relation `ambient_transformation_of_levi` gives the factor at $Y'$ as the factor at $Y$ multiplied by `leviCoverTorusCharacter` at $g$, with the inverse multiplier in the reverse direction. Under the first-root condition and nontrivial barred inertia, `exists_ambient_multiplier_of_levi` obtains one integral $g$ with nonidentity multiplier and a unique such transformed vector for every $Y$.

`ambient_row_cancels_of_levi` takes a detecting element, representatives of the stable class and transports of the weighted terms for pairs related by that element up to `rationalImage`. The orbit comparison turns precisely these transports into the input of `LieIntegralChart.row_cancels`. The factor is evaluated on the specified image of the very point used for each term. The theorem does not construct the measure transports.
