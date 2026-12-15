# Determinant product along a root gallery

`Langlands.RealReductive.CartanGalleryProductStatement R` starts with a gallery for a root basis of a θ-stable Cartan and a complex-linear bracket endomorphism $T$ fixing the complex Cartan modulo the initial positive subspace. It gives a `Gallery.Run` consisting of successive endomorphisms $T_i$, branch choices and complex arguments $t_i$, root parameters $s_i$ and diagonal entries $z_i$ for the root crossed at each step. The initial operator is $T$.

The argument is $s_i$ if $|s_i|\le1$ and $1/s_i$ otherwise, so $|t_i|\le1$. The reciprocal relation is written as $s_i t_i=1$. At step $i$ the next operator is obtained by left multiplication by the corresponding rank-one multiplier. These operators preserve brackets and fix the complex Cartan modulo the positive space of the current chamber. The diagonal entries are nonzero. The variation of the parameter on a positive vector $X$ in that chamber, computed by taking minus half the selected coordinate of $T_i[X,H_i]$, is $z_i$ times the same coordinate of $X$.

If $Q_i$ is the absolute value of the principal minor of $T_i$ on the positive indices in chamber $i$, the product identity is

$$Q_n\left(\prod_i |z_i|\right)^2=Q_0\left(\prod_i\max(1,|s_i|)\right)^2.$$

This is an internal iteration of the single-wall formulas. It compares the product of the diagonal factors with the size of the parameters through just the first and last minors.
