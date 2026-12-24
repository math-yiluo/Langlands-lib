# Finite Fourier series on compact rotations

`Wall.RealKernel.Rotation` is a continuous homomorphism $r$ from the additive real line into the maximal compact $K$ with period $2\pi$. Neither injectivity on the circle nor minimality of the period is needed. `Rotation.test` pairs a smooth induced section evaluated at $k r(t)$ with a continuous linear form on its inducing Hilbert space. Varying $k$ and the form at angle zero separates the sections by `ext_compact` and separation by the continuous dual.

`Rotation.finite` proves that for any compact-finite section $F$ and each such pair $k,L$, the function $f(t)=L(F(k r(t)))$ belongs to some `trigPoly N`. This verifies the finite expansion condition of `RealKernel.Orbit` for these tests. The result is internal to the split real calculation and does not identify a particular rotation subgroup or prove the integral or parity conditions.

Let $V$ be the finite-dimensional span of the compact translates of $F$. The evaluations on $V$ depend continuously on the angle for each vector. Every translate $t\mapsto f(t+s)$ comes from evaluating a vector in $V$, since the inducing action by $(k r(s) k^{-1})^{-1}$ gives this shift. Take the unnormalized Fourier coefficient of each frequency as a linear form on $V$. A finite relation with coefficients $a_j$ among these forms implies
$$
\sum_j a_j\,\operatorname{coeff}_j(f)\, e^{ijs}=0
$$
for every shift $s$, by `coeff_comp_add`. Taking Fourier coefficients in $s$ shows that the forms indexed by the nonzero coefficients of $f$ are linearly independent. The dual of $V$ is finite-dimensional, so this support is finite.

The polynomial with coefficients $\operatorname{coeff}_j(f)/(2\pi)$ on this support has the same unnormalized coefficients as $f$ by `coeff_finset_sum_expMode`. Applying `RealSwapLandingAlgebra.eq_zero_of_coeff_eq_zero` to all translates of the difference proves equality pointwise. The supremum of the absolute frequencies on the finite support bounds the degree, including the empty support case.
