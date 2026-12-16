# Matched real charts on the two frame orbits

`frameBallProjection` sends $g$ to $g^{-1}x$. For a homomorphism $j$ whose
values fix $x$, the projection is invariant under left multiplication by
$j$. Suppose $k$ also fixes $x$ pointwise and the inverse product of $k$ and
a translated section $tf$ gives an open ball chart. If the first variation
of $f$ on $x$ is injective, so is its translate by $t$. Thus the projected
section is injective on small balls by `eventually_injOn_ball_of_strict`.
Given the projected volume and measurability hypotheses,
`hasOrbitBallChart_frame` obtains rectangles whose stabilizer side is the
preimage under $j$ of the image of the small ball under $z\mapsto k(z)^{-1}$.

For `realFrameBallCharts` let $b$ be the invertible real extension of a
symmetric rational coefficient and $e$ an identification of parameter space
$S$ with the skew subspace. Assume the measure normalization of the real
level chart. Assume the line family starts at one, has strict derivative
$z\mapsto b^{-1}e(z)$ and maps neighborhoods of zero onto neighborhoods of
one in the sense of filter equality. Take the two homomorphisms to fix
$(0,1,0)$ and $(1,0,0)$ respectively.

The result gives `HasOrbitBallChart` for both products. In the projected
measures the coefficients at order $\dim_{\mathbb R}(S\times A\times A)$,
with $A$ the real algebra, are `frameBallFactor` and $|\det L_b|$ times this
factor. The ambient products have equal neighborhood filters and share an
observation satisfying `HasChartNorm` for both.

The proof uses the projected volumes in `HermitianBallOrbits`. Relative
coverage of the null level gives ambient coverage by `frameNullProduct_nhds`.
Injectivity of the skew and line differentials permits the comparison in
`frameBallProduct_charts`. Finally, injectivity of each section variation
on the base vector follows by recovering the three entries, using right
cancellation by $b$ and involutivity on the unit orbit.
