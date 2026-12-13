# Matrix coefficient polynomials and the infinitesimal action

`HilbertCoefficientFamily` packages chamber expansions of the matrix
coefficients of smooth $K$-finite vectors, with finite leading sets and
the growth criterion. It carries an integrability condition `C` on each
expansion and coefficient. The default is `IntegrabilityCriterion`.
For square integrability one can use just the sufficient condition at
$p=2$. The polynomial comparison works for any `C` and provides the analytic
part of the comparison in Borel–Wallach (2000), IV.2.5, pp. 79–80, and
IV.3.2, p. 81.

Unitarity on $K$ transfers both compact arguments to the vectors. Uniqueness
of expansions then identifies the polynomials at these arguments with
polynomials at the identity. Fixing the first vector and the exponent $\nu$
gives a linear map of the second vector into polynomials, by applying the
same uniqueness to addition and scalar multiplication.

For $Y$ in the split part, differentiating the group action gives the
coefficient with second vector $d\pi(Y)y$. Termwise differentiation and
uniqueness identify its polynomial with
$\partial_Y p+(\nu(Y)-\rho(Y))p$. For a root vector at $-\beta$, with
$\beta$ positive, `inner_action_dπ_rootVector` writes the coefficient as a
sum with shifts $\beta$ and $2\beta$. Thus `polynomialMap_root` gives zero
when neither upward shift of $\nu$ occurs in any coefficient.

`exists_maximal_polynomial` supplies this maximality. For an irreducible
admissible module, `exists_norm_coefficient_le` and the growth criterion
bound the real parts at the regular element uniformly over all coefficients.
Starting at an active exponent, only finitely many upward root sums can stay
within that bound. Maximize evaluation of the shift at the regular element.
The resulting exponent dominates the original one on the entire closed
chamber, since every positive root is nonnegative there.
