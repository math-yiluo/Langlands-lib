# The complex phase of the Cartan slice denominator

`cartanSliceDenominator` is the factor multiplying the character in `HasCartanSliceNumerator` with the half-sum of positive weights. The base point $b$ belongs to the Cartan subgroup and can be singular. This is an algebraic refinement of the norm comparison in `CartanSliceNormalizedNumerator` for use when comparing complex numerator germs across a wall, as in Knapp, *Representation Theory of Semisimple Groups* (1986), printed pp. 434–436.

For a theta-stable Cartan with full zero group, let $a_i$ be the eigenvalues of $b$ on the negative weight lines and write $z_i$ for the values of those weights at $x$. Then
$$
\Delta_b(x)^2=\left(\prod_i(-a_i)\right) D(b\exp x),
$$
where $D$ is the signed Weyl discriminant. Indeed twice the half-sum is the negative of the sum of negative weights, so the exponential in the square contributes $\prod_i e^{-z_i}$. For each line,
$$
e^{-z_i}(1-a_i e^{z_i})^2=-a_i(1-a_i e^{z_i})(1-(a_i e^{z_i})^{-1}).
$$
The product of the paired factors is the discriminant by `weylDiscriminant_eq_sliceProduct`. No factor $1-a_i e^{z_i}$ has been divided out.

For a continuous family $x=y(p)$ on a connected parameter set, suppose a continuous real function $r$ is nowhere zero there and $r(p)^2=|D(b\exp y(p))|$. The fourth power of $\Delta_b(y(p))/r(p)$ equals the square of the constant product above. This continuous quotient takes values in a finite set and hence is constant. The eigenvalues $a_i$ are nonzero, so the constant is nonzero. This gives `cartanSliceDenominator_eq_const_mul` without choosing a branch of the complex square root.
