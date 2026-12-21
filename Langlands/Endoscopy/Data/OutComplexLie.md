# The complex Lie algebra of a polynomial matrix group

The real Lie algebra `Langlands.LinearLieGroup.lieSubmodule H hH` of a closed matrix group consists of matrices $X$ such that $\exp(tX)\in H$ for every real $t$. Suppose that `IsPolynomiallyDefined H` holds over $\mathbb C$, so membership in $H$ is given by complex polynomial equations in the entries of a matrix and its inverse.

`expUnit_complex_smul_mem` extends the defining exponential condition to every complex parameter $z$. This is an application of the identity theorem, in the form `Langlands.ComplexUnitZariskiClosure.entire_eq_zero_of_eventually_real`. For each defining polynomial $p$, consider

$$ f_p(z)=p\big(\exp(zX),\exp(-zX)\big), $$

where the two matrices supply the entry and inverse-entry coordinates respectively. Each coordinate is analytic because the matrix exponential is analytic and extracting a matrix entry is a continuous complex-linear map. Multivariate polynomial evaluation preserves analyticity. For real parameters the one-parameter subgroup condition makes $f_p$ vanish, so $f_p$ vanishes everywhere. Applying this to every defining polynomial proves the asserted membership.

Taking $z=ti$ for real $t$ gives `smul_I_mem_lieSubmodule`. In particular the real Lie algebra is stable under multiplication by $i$, as needed to regard it as a complex matrix space.
