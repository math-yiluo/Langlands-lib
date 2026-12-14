# Invertible members of commuting pencils

`linearShear X Y Z T r c s` denotes $Y+rX+cZ+sTZ$. This expression
arises when varying one coordinate of a Hermitian frame by a triangular
isometry as in `framePivot`, with a central skew unit contributing the
term involving $T$.

`exists_unit_shear` works with endomorphisms of a finite-dimensional vector
space over a field. Let $T$ be invertible and commute with $X,Y,Z$, and
assume either $X$ or $Y$ is invertible. Let $q$ inject an infinite index set
into the field with zero in its image. For any coefficients $c_i$, some
$i,j$ give an invertible shear with coefficients $q_i,c_i,q_j$.

The elementary argument uses disjoint kernels. For a commuting family
of endomorphisms with pairwise trivial kernel intersections, a finite
sum of kernel vectors can vanish only if every term vanishes. Apply one
family member to remove its term. Commutation keeps each remaining term
in the corresponding kernel, so induction and disjointness give the claim.
In finite dimension an infinite such family must contain a unit, since
choosing a nonzero vector in every kernel would give an infinite independent
family. This applies to $A+q_iB$ whenever $A,B$ commute and have trivial
common kernel, by subtracting two equations.

First choose $i$ making $M=Y+q_iX$ invertible. Use zero if $Y$ is a unit,
or multiply on the right by $X^{-1}$ and apply the pencil argument. Set
$W=ZM^{-1}$. Right multiplication of the shear by $M^{-1}$ now gives
$I+c_iW+q_jTW$. Its constant and linear terms commute and have trivial
common kernel since $T$ is invertible. A second application gives $j$.
