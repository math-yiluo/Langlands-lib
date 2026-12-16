# A common projection for two local parametrizations

`IsOpenBallChart` records that a parametrization at zero maps the neighborhood
filter onto the neighborhood filter of its center and maps sufficiently small
open balls injectively onto open sets.

Let $f:E\to H$ and $g:F\to H$ have the same center. Assume that $f$ maps the
neighborhood filter onto that of the center and that $g$ is continuous at
zero. Suppose there is a continuous observation $o:H\to G$ for which the
strict derivatives at zero of $o\circ f$ and $o\circ g$ are $M$ and $Mi$,
where $M$ is injective and $i:F\to E$ is a linear isometric isomorphism.
The real normed spaces $E,F,G$ are finite dimensional. Then
`exists_common_ballCharts` gives `IsOpenBallChart` for both maps and a single
observation into $E$ satisfying `HasChartNorm` for both.

Choose a linear left inverse $P$ of $M$ and subtract the center value from
$Po$. The new observation $p$ yields strict derivatives $1$ and $i$, hence
the first-order norm estimates. The inverse function theorem applied to
$p\circ f$ and the neighborhood hypothesis on $f$ imply injectivity of $p$
on a neighborhood of the common center. Within that neighborhood, the image
of a small ball can be recovered as the inverse image of its observed image.
`isOpenBallChart_of_projection` uses this identity and the inverse function
theorem to prove openness, injectivity and the neighborhood equality for each
parametrization. The same left inverse argument without the neighborhood
hypothesis gives `eventually_injOn_ball_of_strict` for a single map with
injective strict derivative.
