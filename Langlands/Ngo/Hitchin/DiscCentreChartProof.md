# Central representatives on geometric discs of the line chart

`discCentreChart` proves [DiscCentreChartStatement](DiscCentreChart.md).
The line chart assertion follows by specializing the
[line arc formula](LineArcCentre.md) and comparing two evaluations on a
regular frame. The [pullback assertion](DiscCentrePullback.md) is a
separate application of `RegularTorusChart.hasDiscCentre_pullback`.

For `lineDiscCentre`, take a geometric point $u:\operatorname{Spec} F\to
\operatorname{Spec} k$, a disc $b$ over it and a compatible outer lift $w$.
Give $F$ the $k$-algebra structure induced by $u$. Put $R=F[[t]]$ and
let $\ell:\operatorname{Spec} R\to\operatorname{Spec} F$ be induced by
constant series. The given base equality for $b$ then has exactly the
form required by `LineArcCentreStatement`. The composite of the closed
point with $\ell$ is the identity because taking the constant term of a
constant series recovers its coefficient.

Choose a trivializing open for the line bundle at the image of the closed
point of the disc. Every point of $\operatorname{Spec} R$ specializes to
its closed point, so the whole disc maps into this open. `rangeFrame`
gives a single line frame $z$ there. The compatibility of $w$ makes it a
morphism over the scheme carrying the line bundle.

Under the smoothness and affineness assumptions on the disc group,
apply `LineArcCentreStatement` with its three premises, $z$, $w$ and
$\ell$. Keep the resulting sections and their surjectivity on rational
components. For each affine test $i$ with a compatible regular frame $r$,
`framedTop_widen` identifies the regular chart evaluation with `framedTop`
in the restriction of $z$. The frame `r.widen` keeps both lifts and
regards them over the whole open. The arc formula therefore gives the
pullback of $\psi([m])$ along $\ell\circ i$ for the same section indexed
by $\psi$ on every such test. This proves `HasDiscCentre` with the stated
line chart hypotheses.
