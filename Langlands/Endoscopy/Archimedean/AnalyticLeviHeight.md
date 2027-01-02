# The height in a subgroup model of a real Levi

`AnalyticLeviHeightStatement` compares two realizations of the height used in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, IV.1.1–2, pp. 425–428. The rational description uses the real points of the Levi group scheme $M$ and left coordinates at an origin $z_A$. In analytic parabolic induction the ordinary Levi is a subgroup $J$ of the ambient group of real points, and the twisted Levi may be presented as a separate space $Y$.

`IsLeviModel` requires $J$ to equal the image of $M(\mathbb R)$ in the ambient group. The map $f$ from $Y$ to ambient points must contain $z_A$ in its image and respect both actions of $J$, including the twist on the right. The subgroup carries the topology induced from real points. There is no topology assumption on $Y$.

Under these hypotheses, the group coordinate $e$ defined by $x=i_A(e(x))$ is a topological group isomorphism from $J$ to $M(\mathbb R)$. There is a bijective space coordinate $r$ with $f(y)=i_A(r(y))z_A$. For any real height in a split chart, there is exactly one `Height` on the model satisfying `SplitChart.RealHeight.Realizes`. Its group and space functions are the spectral group and space functions in rational coordinates composed with $e$ and $r$ respectively.

This comparison follows from the closed immersion of the Levi, simple transitivity of the left action and compatibility of the restricted automorphism with the chosen origin. It transports the group continuity required in the definition of `Height` and both translation identities.
