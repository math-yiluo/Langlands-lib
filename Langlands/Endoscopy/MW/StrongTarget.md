# Strongly regular rational targets of an endoscopic norm

`SpaceNorm.StrongTarget N S δ` means that the geometric class attached to
$δ\in S(F)$ contains a strongly regular source point. The point in this
definition lives over $\overline F$. The comparison `SpaceNorm.AtFixed`
identifies this predicate in a rational chart with `NormData.Strong`.

`StrongTargetStatement` gives the existence assertion of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.1.9, p. 13, in a
more general setting. Take a characteristic-zero field, a geometric norm
chart with Weyl compatibility, finite geometric outer order on the source,
a connected reductive target group $H$ and the induced space $S$ for the
map of centers given by restriction. The affineness hypotheses and the
local finite type hypothesis on the source are those for the rational
chart construction `PointNormStatement`.

Then $S(F)$ is nonempty if and only if it contains a relatively strongly
regular point. For every $x\in S(F)$ and every rational twisted space
structure restricting the geometric actions, there is a Zariski open
$V\subset H$ with $V(F)$ nonempty such that $p x$ is relatively strongly
regular for every $p\in V(F)$. This uses the geometric norm open and
Zariski density over an infinite field. It applies even without the
quasi-split inner hypothesis of I.1.9 on the source. Finding a *rational*
matching source element is a separate assertion.
