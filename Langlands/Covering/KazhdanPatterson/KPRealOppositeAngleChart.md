# Opposite real angle chart on the adelic cover

`KPRealOppositeAngleChartStatement` gives the cotangent factorization for
the lift of the negative quarter-turn, assuming the positive-quarter-turn
factorization and continuous identity-based lifts of the upper root and
positive coroot. The upper-root and positive-coroot factors keep their
parameters. The rotation angle becomes \(\theta-\pi\).

The half-turn projects to the diagonal with entries \(-1\) at the two
adjacent coordinates. Equal diagonal entries there make it commute with
the upper-root transvections, and both it and the positive coroot are
diagonal. For either real one-parameter family, multiplication on the left
or on the right by the lifted half-turn gives two continuous lifts of the
same map, agreeing at zero. Covering-map uniqueness gives commutation
upstairs, also for the inverse half-turn. Factoring the negative
quarter-turn as that inverse times the positive quarter-turn and moving
the inverse past the upper root and coroot yields the shifted angle.

`realRankOneIntegral_eq_opposite_angleIntegral` applies the cotangent
substitution with that shifted angle. The unipotent covariance,
positive-coroot covariance of exponent \(u+1\), and flatness on the
rotation slice give the angle weight \((\sin\theta)^{u-1}\) and the
amplitude evaluated at \(\theta-\pi\).
