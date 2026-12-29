# Integral and simple-pole cosets for the unramified pair

This module gives the change of coordinates needed for the
one-dimensional affine Springer fibre in Halleck-Dubé, Lemma 16.21,
pp. 159–160. We use the torus projection of `PairPoleCoordinates`
and the rank-one identity of `UnramifiedRootOpposite`.

Write $L$ for the inertia fixed field and $K$ for the integral model
subgroup over $L$. The valuation of a nonzero element of $L$ is an
integer. Thus a parameter satisfying $0\leq\nu(s)+1$ is integral or
has valuation exactly $-1$. The latter parameters are bundled in
`PoleParameter`, with the nonzero field element recorded as a unit
of the field. Their inverses have valuation one.

Fix the coordinates from `PoleCoordinates` and denote the upper and
lower maps by $u_+$ and $u_-$, and the coroot by $d$. For a simple pole
$s$ and an arbitrary group element $a$, `lower_upper` and `upper_lower`
give the two forms of the coordinate change
$$
  a u_-(s)K=a d(s)^{-1} u_+(s)K,\qquad
  a u_+(s)K=a d(s) u_-(s)K.
$$
The correction terms in the rank-one identity are integral because
$s^{-1}$ is integral.

For torus elements $a,b$, equality $a u_-(s)K=b u_-(t)K$ implies
$a^{-1}b\in K$. Indeed the upper projection gives the conclusion
with the correction $d(s)d(t)^{-1}$, which is integral since
$s/t$ has valuation zero. For $a=b$, equality holds exactly when
$t-s$ is integral, by conjugation with the integral Weyl element.
Finally $aK$ cannot equal $b u_-(s)K$. Applying the upper projection
with parameter zero on the first side would force $s$ to be integral.
