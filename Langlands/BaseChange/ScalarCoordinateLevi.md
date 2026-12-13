# Levi coordinates for a product of scalar actions

Let $e$ identify $K^r$ linearly with $\prod_i L_i^{d_i}$ for a finite family
of finite field extensions of $K$. Suppose $T$ acts there by multiplication by
$x_i\in L_i^\times$ in each factor.
`Langlands.BaseChange.ScalarCoordinateLevi` gives one matrix $a$ conjugating
$T$ into a standard Levi. For every coordinate $k$ of factor $i$ there is a
block with determinant $N_{L_i/K}(x_i)$. For any $u\in K^\times$, the same
$a$ conjugates the operator scaling just that coordinate by $u$ to the block
scalar with $u$ on this block and $1$ elsewhere.

This is a linear algebra step for calculating the determinant characters in
the centralizer restriction in Kazhdan and Patterson, *Towards a generalized
Shimura correspondence*, Theorem 5.2, p. 212. It also applies without local
field hypotheses.

In `scalarCoordinateLevi`, enumerate the pairs $(i,k)$ and use one block of
size $[L_i:K]$ for each. The equality of total dimensions follows from $e$.
Take a basis of each copy of $L_i$ over $K$. The resulting coordinate maps
together separate vectors, so assembling their rows yields an invertible
matrix $a$. Compute the action of the Levi embedding by summing along each
block row. The action of $T$ in a block is the multiplication matrix, whose
determinant is the norm by `Algebra.norm_eq_matrix_det`. The final identity
uses linearity of the coordinate maps on the scaled block and the unchanged
coordinates on all other blocks.
