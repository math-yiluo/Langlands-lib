# Heights in the perturbation of a source point

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.2, pp. 185–189, and II.1.5, pp. 194–196, use the
weights $v_L(g)$ of the larger Levis and their restrictions in
parabolic coordinates. `HeightsAt` and `FaceHeights` specify the
compatibilities of the logarithmic heights needed here to apply the
family product calculation to these weights.

At $g$, `HeightsAt D g H` requires $H_P$ to be the lift to $a$ of
the relative height of `D.A` plus a common vector. For a larger Levi
of split space $L\ne a$ it requires

$$
 \operatorname{pr}_L H_P = z_L + H_S^G(g)
 \qquad(S\subseteq P).
$$

Here $S$ is a chamber in $L$, $P$ is an extending chamber in $a$
and both are indexed by their positive root sets. The rightmost
vector is the relative height of the larger Levi included in $L$.
The projection is orthogonal and $z_L$ is independent of $S,P$.
The common translations do not change the volumes of the hulls of
the negative relative heights.

`FaceHeights A B` requires such an array at each ambient $g$. For
each face $Q$, take an Iwasawa expression $g=i(x)uk$ in its chart.
The same array restricted to $P\mapsto Q\cup P$ must satisfy
`HeightsAt` for the lower Arthur data at $x$. Only existence is
required. No condition is imposed on array entries outside the
chambers used by these formulas.
