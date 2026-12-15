# Local characters of linear height weights

Let $h(g)$ be the vector of block determinant heights of a cuspidal datum,
$H$ a real linear map from these coordinates to a Euclidean space and $z$ a
complex parameter vector. The function `datumHeightWeight` is
$\exp(\sum_j z_j (Hh(g))_j)$. In the negative exponential convention of
`heightHeckePhase` its displacement is $-Hh(g)$.

For a place $v$ of residue cardinality $q$, `datumBlockDisplacement` assigns
$\log(q) H e_i$ to block $i$. Its negative exponential phase
`datumBlockPhase` is the character value for determinant of valuation one.
`isBlockHeckeWeight_datumHeightWeight` verifies all three transformation laws
of `IsBlockHeckeWeight` for these parameters.

Right compact invariance and parabolic multiplicativity follow from
`cuspidalDatumHeight_mul_standardCompact` and
`cuspidalDatumHeight_parabolic_mul`. To compute the value on an inserted
local parabolic, `cuspidalDatumHeight_insert` passes the Levi projection
through local insertion and applies `determinantNorm_localInclusion`.
The normalized determinant norm is $q^{-\operatorname{ord}_v(\det)}$, so
its logarithm supplies the minus sign in the character value. Expanding the
height in the coordinate basis and using `heightHeckePhase_sum` gives the
product over blocks. No condition on the rank of $H$ is needed.
