# Congruence covariance by alternation

`Langlands.Endoscopy.Tempered.pfaffianSum_laws` proves
`PfaffianSumStatement`. Write $P(A)$ for `pfaffianSum e A`, where
$e:J\times\{0,1\}\to I$ is the given bijection.

For a family $v$ indexed by $I$, take the product of
$v_{e(j,0)}^t A v_{e(j,1)}$ over $j\in J$. Updating one vector affects
only the factor of its pair. Factoring that term out proves multilinearity.
Alternatize this product and evaluate on the columns of $g$. Expanding the
alternation gives $P(g^t A g)$. At the standard basis it gives $P(A)$.
By `AlternatingMap.eq_smul_basis_det` the first value is the second
multiplied by the determinant of the column family, equal to $\det g$.
For homogeneity, take one copy of the scalar out of each factor and pull
the resulting power outside the sum.
