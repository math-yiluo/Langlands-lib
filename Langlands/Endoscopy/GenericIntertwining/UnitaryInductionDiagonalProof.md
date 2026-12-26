# Triangular forms by evaluation on two cosets

The module proves `unitaryInductionDiagonal : UnitaryInductionDiagonalStatement`, the statement of `UnitaryInductionDiagonal`. Its three parts are proved by the auxiliary lemmas `sort`, `subgroup` and `other` of the namespace `UnitaryBlocks.Induction`, with the linear equivalences `copies`, `exchange` and `evalTwo`.

## Sorting

Sort the labels by height (`Tuple.sort` of the height along an enumeration of the finite set), pull the coordinate basis back to the representation space and test the leading-coordinate formula on each basis vector. The $j$-th basis vector has a single nonzero coordinate, at a label whose height is at most that of the $i$-th label whenever $j\le i$. So the formula computes every matrix entry on or below the diagonal: it is the diagonal value on the diagonal and zero below it. This gives `DiagonalOn`.

## Induction from an index two subgroup

For induction, evaluation at $1$ and an outside element $s$ (`evalTwo`) is injective by covariance of the functions on each coset (`ClassicalReflection.Unitary.Cocycle.coind_ext`). It is an isomorphism by the dimension formula for induction (`FiniteRepresentation.rank_induce`), as the index is two. The equivalence `copies` writes a pair of coordinate vectors as one vector indexed by `Bool × ι`, the second copy at `true`.

When $w$ lies inside the subgroup (`subgroup`), right translation by $w$ acts in these coordinates by the original actions at $w$ and $sws^{-1}$. Use the given height and coordinates on each copy separately.

When $w$ lies outside (`other`), take $s=w$. Writing $R$ for the original representation, translation acts as $(u,v)\mapsto(v,R(w^2)u)$. In the given coordinates for the square, use the new coordinates $a_i u_i+v_i$ and $a_i u_i-v_i$ (`exchange`), both with the original height at $i$. The inverse takes their sum divided by $2a_i$ and their difference divided by two. Vanishing at higher positions therefore gives the required vanishing in the original coordinates. Substituting the leading term $a_i^2u_i$ proves that the new leading scalars are $a_i$ and $-a_i$.
