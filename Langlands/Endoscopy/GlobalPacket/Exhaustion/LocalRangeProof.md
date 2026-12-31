# From compact admissibility to a common image bound

`localRange` first commutes the bounded operator $\rho(k)$ with a vector
integral and uses left Haar invariance to replace $f(x)$ by $f(k^{-1}x)$.
Left-invariant tests thus have fixed image. For the normalized subgroup
indicator the zero fixed-space case follows immediately. If the fixed space
is the distinguished line, preservation of the inner product shows that
pairing the average with the unit vector $u$ gives $\langle u,y\rangle$.
This determines the scalar on that line.

For compact $K$, let $W$ be the continuous part of the finite-dimensional
bound $V$, with the uniform norm. It embeds linearly into $V$. Let $U$ be
the subspace of vectors $y$ for which every coefficient
$k\mapsto\langle z,\rho(k)y\rangle$ belongs to $V$. For a unit vector in $U$
the diagonal coefficient belongs to the closed unit ball of $W$. This ball
is compact. The tube lemma applied to the difference of evaluation at the
identity and at $k$ gives a common neighborhood on which the diagonal
coefficient differs from $1$ by less than $1/32$. The squared norm identity
then gives $\|\rho(k)y-y\|\le 1/4$.

Strong continuity and isometry give joint continuity by the triangle
inequality. Use normalized Haar measure on $K$ and apply
`Langlands.Archimedean.exists_finiteRank_smallDisplacement` with compact
admissibility. The resulting finite-rank operator moves unit vectors of $U$
by at most $1/2$. Its restriction to $U$ is injective by normalizing any
nonzero kernel vector. Thus $U$ is finite-dimensional.

Finally integrate the $W$-valued function sending $x$ to
$k\mapsto f(k^{-1}x)\langle z,\rho(x)y\rangle$. It is continuous by currying
and supported in $K\operatorname{tsupp} f$. Evaluation commutes with this
integral. A left translation of the integral identifies its value at $k$
with $\langle z,\rho(k)R(f)y\rangle$, proving $R(f)y\in U$ throughout the family.
