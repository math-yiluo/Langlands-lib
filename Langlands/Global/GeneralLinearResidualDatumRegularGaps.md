# Gram regularity from ordered block gaps

Take a number field $F$ in `Type` and a `DatumGramContour` $C$ for a
cuspidal datum of block ranks $d_i+1$ summing to $a+1$.
For every $R\in\mathbb R$, `exists_gap_regularAt` gives $A\in\mathbb R$
such that every $u$ in the real centred space `DatumCentreSpace d` with
$u_i-u_j>A$ for all $i<j$ satisfies `C.RegularAt R (C.centreEquiv.symm u)`.
The threshold works simultaneously for all such $u$.

`rootValue` evaluates the real root functional of the standard parabolic
presentation on the real part of this Gram parameter. By definition,
regularity means that each unipotent root has value strictly above $R$.
Using `point_eq` at imaginary argument zero, `source_eq_centres` and
`datumBlockParameter_eq_sum`, the restriction of the real part to the
diagonal torus is the sum of the restricted block determinants with
coefficients $u_i$. Thus `StandardParabolicFamily.realRootFunctional_eq`
and `diagonalForm_blocks_root` identify the value for a restricted
root $e_r-e_s$ with the difference of the corresponding block centres
times `diagonalRootScale`.

A unipotent root comes from a positive root, so $r<s$ by the strictly
decreasing standard cocharacter. The block order is weakly increasing
by `index_lt_index_of_block_lt`. Equality of the two block indices would
force the value to be zero even at the regular point supplied by
`exists_regularAt 0`, which is impossible for a unipotent root. The
scale is positive by `diagonalRootScale_pos`. An upper bound for $R$
divided by this scale over the finite set of positive roots gives the
claimed $A$. This also works when there are no unipotent roots.
