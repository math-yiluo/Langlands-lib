# Relative scales from a common stabilizer density

Consider two real orbit charts with the same ambient measure, common
local image filter and common first-order norm. The projected sides
have dimension $m$ and nonzero leading coefficients $b$ and $db$.
Attach the same measurable subgroup of finite ambient mass at a second
factor. Assume the two projected subgroup images are measurable with
masses $x$ and $y$, with $y$ positive and finite. Let $s,t$ be the two
uniform rectangle scales for the resulting product measures.

`HasOrbitBallChart.transfer_stabilizer` assumes that the first
stabilizer cylinder mass factors as a fixed mass $z$ times the ball
mass in a chart with coefficient $a$ in dimension $n$. For the second
stabilizer cylinder mass $D(r)$ it gives

$$\lim_{r\downarrow 0}\frac{D(r)}{r^n}=
  \frac{a\,(zx/(dy))}{s/t}.$$

Masses in the real formula are interpreted via `ENNReal.toReal`,
including when $x$ or $z$ is infinite. `HasRelativeOrbitDensity` records
such a limit with a positive finite relative scale. Its `unique` lemma
uses uniqueness of real limits to recover that scale when the numerator
is nonzero.

The proof uses `HasOrbitBallChart.relation` for each chart. The first
relation gives ambient coefficient $azbx/s$ for the real measure scaled
by the subgroup mass. `HasBallImageVolume.transfer` preserves this
coefficient. The second relation recovers the stabilizer coefficient by
multiplying by $t$ and dividing by $dby$, cancelling $b$.
