# Density of the source-regular matching rows

`strongDensity` proves [`StrongDensityStatement`](RegularDetection.md).
It is a density input for the injectivity of transfer in Proposition I.4.11(i),
p. 96, of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (`moeglin-waldspurger-2016-twisted-stabilization-1`). The transfer
identities of I.2.4 pp. 34–35 and I.3.3 p. 60 concern the upstairs points
whose projections are strongly regular relative to the source. As
[`RegularDetection`](RegularDetection.md) explains, testing on these points
determines a stable class once they are dense. The theorem below supplies that
density.

Let $F$ be a nonarchimedean local field of characteristic zero, $G$ a connected
reductive source with a twist $\alpha$ of finite geometric outer order,
$N$ [norm data](GeometricNorm.md) from $(G,\alpha)$ to $(H,\theta)$ and $E$ an
[auxiliary space](Auxiliary.md) of $(H,\theta)$ over $(J,\varphi)$. The claim is
that the [matching rows](MatchingRows.md) `N.rows E` are dense in the space
`Regular φ` of strongly regular $F$-points of $J$. A point $\delta$ lies in the
rows when its projection `E.project δ` to $H(F)$ lies in `N.strongLocus`, that
is, it has a strongly regular source witness over $\overline F$.

## Proof

The theorem is the projection `NormDensityStatement.strong` of
[`NormDensity`](NormDensity.md), applied to `normDensity`, the proof of
`NormDensityStatement` in [`NormDensityProof`](NormDensityProof.md). The
argument runs as follows.

1. *Downstairs.* The auxiliary space makes $H$ quasi-split (`E.downstairs`) and
   $\theta$ geometrically inner (`E.innerDown`). The scheme underlying $H$ is
   affine because its structure morphism to $\operatorname{Spec} F$ is affine,
   and $H$ is smooth because it is connected reductive. So `normDensity` applies:
   the interior of `N.strongLocus` is dense in $H(F)$.
2. *Pull back to $J(F)$.* In `NormData.rows_dense`, the projection
   `E.project : J(F) → H(F)` is continuous and open (`E.continuous_project`,
   `E.isOpenMap_project`). Hence the inverse image of the dense open interior of
   `N.strongLocus` is open and dense in $J(F)$, since inverse images under open
   maps preserve density.
3. *Restrict to the regular points.* The group $J$ is connected reductive
   (`E.upstairs`) and $\varphi$ is geometrically inner (`E.innerUp`). By
   `TransitionDensity.dense_regular` the interior of the strongly regular locus
   of $J(F)$ is dense. Two dense sets, one of them open, meet in a dense set.
   So the inverse image from step 2 meets the regular locus densely, and its
   trace on the subspace `Regular φ` is dense there. This trace is open in
   `Regular φ` and contained in `N.rows E`, so the interior of `N.rows E` is
   dense.
4. A set whose interior is dense is dense, which gives `Dense (N.rows E)`.
