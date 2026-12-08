# A polynomial positive on the conormal spaces at regular elements

For a finite-dimensional group of the Harish-Chandra class,
`harishChandraTransverseCovectorPolynomial` is the homogeneous polynomial on
the dual of its real Lie algebra obtained from
`adjointTransverseCovectorPolynomial` using finite bases for the Lie algebra
and its center. The real Lie algebra has central radical by the class
hypotheses. The inner complex adjoint action fixes every element of the real
Lie algebra center, so the polynomial is invariant under covector pullback
by group adjoint maps.

Left translation identifies a covector at $g$ with a Lie algebra covector.
In this identification it annihilates the tangent directions to the
conjugacy orbit exactly when it annihilates the range of
$\operatorname{Ad}(g^{-1})-1$. At a Harish-Chandra regular point,
`hasSplitAbelianAdjointFixedSpace_of_isHarishChandraRegular` shows that the
kernel of this difference is abelian and complements its range. Applying
`eval_adjointTransverseCovectorPolynomial_pos` to the inverse adjoint map
then gives strict positivity at every nonzero conormal covector.
