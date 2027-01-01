# Lifting over the geometric adeles

Let $f:X\to Y$ be a smooth surjection with geometrically connected fibres between finite type schemes over a number field $F$, with $X$ affine and $Y$ separated. Suppose $X(\mathbb A_F)$ is nonempty. Then
$$
X(\overline F\otimes_F\mathbb A_F)\longrightarrow Y(\overline F\otimes_F\mathbb A_F)
$$
is surjective. The target point may itself require a finite extension of $F$.

This auxiliary result for Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §9.3, p. 393, (9.3.1), adapts `TwistedElliptic.CosetChart.lift_geometric` to a source with an adelic point. The motivation is the conjugacy relation on a semisimple orbit. The diagonal at an adelic point gives a pair with a conjugator even when the orbit has no known rational point. Lifting arbitrary geometric adelic pairs then tests membership in the geometric class.
