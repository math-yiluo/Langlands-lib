# Lower bounds from small compact displacement

Let $R$ be a continuous representation on a complex Hilbert space $H$,
admissible for a compact Hausdorff subgroup $K$ acting isometrically.
For an identity neighborhood $U$ in $K$, `smallDisplacementSet` consists of
the unit vectors $x$ with $\|R(k)x-x\|\le 1/4$ on $U$.

`exists_finiteRank_smallDisplacement` gives a single finite-rank operator
$A$ with $\|Ax-x\|\le 1/2$ on that set. A normalized continuous weight
supported where displacement is small gives an average within $1/4$ of
$x$. Approximate the weight uniformly to within $1/4$ by a left-finite
weight using `dense_finiteWeights_of_compactGroup`. Isometry and the
probability normalization of Haar measure bound the second error by $1/4$.
The matrix realization `exists_leftRegular_matrixType` permits application
of `finiteDimensional_range_compactWeightedOrbit` by admissibility.

Suppose $j,T:V\to H$ and $J:V\to W$ satisfy
$\langle Tu,jv\rangle=\langle Ju,Jv\rangle$ in the two Hilbert pairings,
with $T$ of dense range. `exists_test_bound_smallDisplacement` gives a
uniform strictly positive lower bound on $\|Jv\|^2$ for $jv$ in this set.
Indeed, the radius-two closed ball of the range of $A$ is compact and
contains each $Ajv$. A finite cover by balls of radius $1/4$ centered at
$Tu$ gives a finite list of $u$ such that some $Tu$ lies within $3/4$ of
$jv$. Then $1/4\le |\langle Tu,jv\rangle|\le\|Ju\|\|Jv\|$. Taking one
plus the sum of the finitely many $\|Ju\|$ gives a positive common upper
bound for these factors.
