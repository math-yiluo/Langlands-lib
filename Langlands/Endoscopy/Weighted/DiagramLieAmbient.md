# Integral conjugation in the ambient Lie algebra

For a `LiePinnedCover` write $d$ for its rational differential into the ambient group. Its `rationalImage` is the image of the covering subgroup's **rational points**. By naturality of the adjoint action and injectivity of $d$, two rational Lie vectors are conjugate under the covering subgroup over the ground field exactly when their images are conjugate by `rationalImage`.

Suppose a `Face` exhibits the subgroup as the preimage of the ambient centralizer. For the pinned matching and integral data of [`DiagramLieCoverIntegral`](DiagramLieCoverIntegral.md), `differential_torusConjugation` proves
$$
d(e_g Y)=\operatorname{Ad}(g)d(Y)
$$
for every integral ambient torus point $g$. Extend both sides to the geometric field, commute extension with the differential, and use `extend_coverTorusConjugation` to replace $e_g$ by conjugation by a lift matching the Levi roots. The [face realization](LiePinnedCoverAction.md) intertwines that action with the ambient action. Injectivity of extension descends the equality.

Consequently an ambient conjugation relation between $d(Y)$ and $d(Y')$ determines $Y'$ uniquely. Under this relation `ambient_transformation` gives the factor at $Y'$ as the factor at $Y$ multiplied by `coverTorusCharacter` at $g$, with the inverse multiplier in the reverse direction. Under the first-root condition and nontrivial barred inertia, `exists_ambient_multiplier` obtains one integral $g$ with nonidentity multiplier and a unique such transformed vector for every $Y$.

`ambient_row_cancels` takes a detecting element, representatives of the stable class and transports of the weighted terms for pairs related by that element up to `rationalImage`. The orbit comparison turns precisely these transports into the input of `LieIntegralChart.row_cancels`. The factor is evaluated on the specified image of the very point used for each term. The theorem does not construct the measure transports.
