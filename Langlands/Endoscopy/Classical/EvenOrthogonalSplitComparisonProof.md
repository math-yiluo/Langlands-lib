# The split even orthogonal group in row and column coordinates

`Langlands.Endoscopy.EvenOrthogonal.splitComparison` proves
[`SplitComparisonStatement`](EvenOrthogonalStatement.md) over any field $F$
of characteristic zero. For $m\geq 0$, $d\in F^\times$ and a chosen
$r\in F$ with $r^2=d$, the group isomorphism from `full m d` to
`orthogonalGroup (Half m) F` sends $g$ to the matrix `sourceMatrix r g`.
It identifies `special m d` with the determinant-one subgroup.

## Comparing the matrix equations

Let $J$ be `polarMatrix (Half m) F`. The column equation $A^tJA=J$
gives $(JA^tJ)A=1$ since $J^2=1$. For square matrices over a field,
`mul_eq_one_comm` gives $A(JA^tJ)=1$. Multiplying on the right by $J$
yields $AJA^t=J$. Applying this argument to $A^t$ proves the converse.

The [row-vector model](../../GroupScheme/OrthogonalMatrix/Basic.md) uses
the quadratic form with matrix $Q$ satisfying $Q+Q^t=J$. Membership
requires the defect $D=AQA^t-Q$ to be alternating. By
`defect_add_transpose`, the row equation gives $D+D^t=0$. In particular
$2D_{ii}=0$, so every diagonal entry vanishes in characteristic zero.
These two conditions give alternation by `isAlt_iff`. Conversely,
`mem_orthogonalGroup_iff'` gives the row equation from membership.
Thus the very same matrices give the two models, with multiplication
in the same order.

## Specializing the image theorem

Apply [`sourceStatement`](EvenOrthogonalSource.md) to the trivial Galois extension $F/F$. Each
$F$-automorphism fixes all entries of every matrix. It cannot send $r$
to $-r$, since $r^2=d\ne 0$ and the characteristic is zero. The image
criterion therefore reduces to $A^tJA=J$. By the preceding comparison,
`sourceMatrix r` takes values in the row-vector group and reaches every
element. Its injectivity and product formula from `SourceStatement` give
the multiplicative equivalence.

Finally, the determinant formula over $F/F$ identifies the matrix
determinant with the value in $F$ of `det m d g`. The latter unit is one
exactly when its value is one, giving the claimed kernel comparison.
