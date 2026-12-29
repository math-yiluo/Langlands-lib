# An adelic test normalized along a closed subgroup

For lifting tests in the central spaces of Arthur, *A stable trace formula I*, §3, pp. 38–39, it is useful to normalize a smooth compactly supported function on a family of orbits. This derived result works for any closed subgroup, including the norm-one part of the centre.

Let $B=G(\mathbb A_F)$ for an affine group scheme locally of finite type, smooth of relative dimension $d$. Let $Z$ be a closed subgroup of $B$ with regular right invariant Haar measure $dz$. For every compact $C\subset B$, `adelic_cutoff` gives a nonnegative real function $a$ whose complexification is an adelic test and such that
$$
\int_Z a(zx)\,dz=1\qquad (x\in ZC).
$$

Choose a nonnegative adelic test of integral one by `exists_normalizedAdelicTestFunction`. Use `exists_cutoff` to average a compact continuous function on the right against this test. This gives the required normalization and nonnegativity, and `cutoff_support` gives compact support. Complexification identifies the result with the right convolution in `adelicRightConvolutionDifferentiation`, hence it is adelically smooth.

The remaining test condition is a common open subgroup of the finite adelic points fixing the function on the left. `leftLevel` is the left stabilizer. For `test_of_smooth`, let $L$ be a right level and $S$ the closed support. The map $(k,x)\mapsto x_f^{-1}kx_f$ sends $\{1\}\times S$ into $L$. Compactness gives one neighbourhood of $1$ that works for all $x\in S$. Intersecting with its inverse handles translates entering $S$ as well. Thus `leftLevel` is open.

Finally `cutoff_mul_test` allows multiplication of such a cutoff by any adelically smooth complex function. The infinite slices are products of plot-smooth functions, and the intersection of the right levels works on the product. Compact support then supplies the left level as above.
