# Polynomial avoidance on fixed coefficient vectors

Let $K/k$ be the finite splitting extension of the pencil and let $f$ be a nonzero polynomial over $K$ in the generator coordinates, of total degree strictly less than $|k|$. For any split branch $o$, `FibrePoint.exists_fixed_ne_zero` gives a vector fixed by its stabilizer at which $f$ is nonzero. The generators are assumed to have linear deck action.

The proof first considers a polynomial on a finite set of variables. If it vanishes on the grid consisting of the image of $k$ in every coordinate, the bound on its total degree bounds each separate degree by less than the grid size. Mathlib's `MvPolynomial.eq_zero_of_eval_zero_at_prod_finset` makes it zero, a contradiction.

For a basis $b_j$ over $K$, `basisForms` expresses the standard coordinates of $\sum_j x_j b_j$ as linear polynomials in the $x_j$. Substitution of these forms does not increase total degree by `CommutativeAlgebra.totalDegree_aeval_le`. The result is nonzero since a point of nonvanishing for $f$ from the grid argument can be written in this basis. Applying the grid argument a second time to the substituted polynomial gives nonvanishing on a combination with coefficients in $k$.

Finally choose the basis furnished by `DiagonalFixedBasis`. Since the stabilizer acts linearly over $k$ and fixes every basis vector, it fixes the combination just obtained. This derivation needs no bound on the order of the stabilizer relative to the characteristic.
