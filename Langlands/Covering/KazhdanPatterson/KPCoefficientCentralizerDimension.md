# Dimension of the rational coefficient centralizer

For a block shape $B$ of positive rank $r$ and a Levi element $x$ over a field
$F$ of characteristic zero, let $s$ be the embedded semisimple part of $x$.
`kpCoefficientAlgebra B x` is the subalgebra of $r$ by $r$ matrices commuting
with $s$ and all block scalars. The construction gives a linear algebra version
of the dimension argument for the coefficient comparison in Mezo, *Comparisons
of general linear groups and their metaplectic coverings II*, proof of Theorem
A(ii), p. 571.

`mem_kpCoefficientAlgebra` identifies the invertible matrices in the algebra
with the centralizer of $s$ inside the Levi. It uses the block-scalar detection
lemma of `KPLeviPowerSupport`. For a number field, the rational matrices lying
in `kpLeviCoefficientCentralizer` are exactly these invertible matrices. Indeed,
the off-block zero equations and the commutation relation descend by injectivity,
and the rational Levi already satisfies the norm-one conditions.

If the subspace is the full matrix space, all block scalars commute with every
invertible matrix, so each is scalar by the description of the center of the
general linear group. Two different blocks could be distinguished by the
entries $1$ and $-1$. Thus there is one block, and the same center argument
makes $s$ scalar. Conversely in this case all the defining equations are
commutations with scalars. Strict monotonicity of dimension gives
`kpCoefficientAlgebra_finrank_lt` in all other cases.

`CoefficientDescent.compare_of_smaller` combines the dimension inequality
with the scalar reduction and the semisimple volume comparison. For rank
above one under `KPMezoAssumptionOne`, it proves equality of the primary
coefficient and the covering coefficient at its power given descent data,
equality at nonidentity unipotent classes in the single-block case, and
comparison on supported nontrivial unipotent parts with centralizer algebra
of dimension strictly below $r^2$. It uses the dimension of this explicit
matrix algebra throughout.
