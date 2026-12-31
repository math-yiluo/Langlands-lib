# Stable and signed sums in determinant coordinates

Let $e:Y\simeq Q$ label a family by the quadratic idèle norm quotient, and let a finite selection give the equivalence $a:Q_0\times\{0,1\}^A\simeq Q$ of `QuadraticDeterminantCoordinates`. For the stable sum take $\epsilon=1$ and $\chi_\epsilon=1$. For the endoscopic sum take $\epsilon=-1$ and let $\chi_\epsilon$ be the determinant sign. These are `twist = false` and `twist = true` respectively.

`Selection.tsum_slice` proves, for finitely supported complex values $W$ on $Y$,
$$\sum_y\chi_\epsilon(e(y))W(y)=
\sum_{x\in Q_0}\chi_\epsilon(x)\sum_{b:A\to\{0,1\}}
\left(\prod_i\epsilon^{b_i}\right)W(e^{-1}(a(x,b))).$$
The inner sum is `slice`. The proof obtains summability by containment of supports, reindexes by the composite equivalence, applies the product summation theorem and uses `weight_assemble`.

Suppose for each $x$ the value at $(x,b)$ is given by a finite sum of products
$$\sum_{j\in J_x}c_{xj}\prod_i w_{xji}(b_i).$$
Then `slice_expansion` replaces the inner sum by
$$\sum_{j\in J_x}c_{xj}\prod_i\big(w_{xji}(0)+\epsilon w_{xji}(1)\big).$$
Indeed `prod_pair` expands a product of two-term sums using `Fintype.prod_sum`, and the two finite sums commute. `tsum_expansion` makes this substitution under the outer sum without interchanging the outer sum and the expansion. Thus individual terms of the expansion need no separate summability assumption. For a single product with $w_i$ independent of $x$, `tsum_tensor` pulls the product of the pairs outside the sum.

This is an internal summation identity for the weights used in elliptic $\mathrm{SL}_2$ stabilization. A product expansion of actual orbital values is an input to the factorized formulas.
