# Power maps for the two terms of the twisted torus complex

These lemmas verify the power and torsion hypotheses of `finite_fibre`
for the dual torus quotients occurring in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.7.5,
pp. 1234–1236. Let $Y$ be the cocharacter lattice and write
$\widehat T=\operatorname{Hom}(Y,\mathbb C^\times)$. Fix $n>0$.

`first_root` lifts a representative in $\widehat T$ through the
$n$-th power map on $\mathbb C^\times$. This map is surjective by
algebraic closedness and $Y$ is projective over $\mathbb Z$.
Projecting the lifted character gives an $n$-th root in
$\widehat T/\widehat T^{\widehat\theta,0}$.

For a subgroup $L\leq Y$ and its annihilator $N$, choose representatives
of the $n$-torsion classes of $\widehat T/N$. Their $n$-th powers
annihilate $L$, so evaluation on a finite generating set of $L$ gives
tuples of $n$-th roots of unity. If two tuples agree, the ratio of the
representatives annihilates the generators and hence all of $L$.
The classes coincide, which proves finiteness.

`first_torsion` identifies the fixed subgroup with the annihilator of
the span of $y-\theta^{-1}y$ in the coweight convention of `dualAction`.
By `dualNeutralAnnihilator`, the neutral component of this annihilator,
which is `neutral D θ`, is the annihilator of the saturation of the
lattice. `second_torsion` uses the description of the dual centre as
the annihilator of the coroot span. The preceding argument applies in
both cases.
