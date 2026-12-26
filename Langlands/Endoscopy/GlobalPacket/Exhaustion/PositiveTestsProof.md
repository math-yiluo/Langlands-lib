# Convolution squares approximating local probability kernels

`positiveTests` proves `PositiveTestsStatement`. Index the family by all pairs consisting of a level containing the initial set and a test at that level that is allowed and acts on the full canonical Hilbert space by a positive square.

For a prescribed open identity neighbourhood $U$ take an open identity neighbourhood $W$ with $W^{-1}W\subset U$. Use `SymmetricKernelsStatement` to find a symmetric test $f$ within $\min(1,\delta/3)$ in Haar $L^1$ of a nonnegative probability kernel $g$ supported in $W$. Take $f^* * f$ using `SymmetricAlgebraStatement`, where $f^*(x)=\overline{f(x^{-1})}$. Its action is the adjoint of the action of $f$ times the action of $f$. Use `AllowedLevelsStatement` for this new function, enlarging the resulting threshold to contain both the initial and the prescribed sets.

Compare with the real convolution of $g(x^{-1})$ and $g(x)$. This kernel is nonnegative, and a nonzero integrand requires $y^{-1},y^{-1}x\in W$, hence $x\in U$. Haar inversion invariance follows from adelic unimodularity. The measure-preserving substitution $(y,z)\mapsto(y,yz)$ gives integrability on the product and the product formula for the integral, so the new kernel has mass one.

For the error, apply the triangle inequality under the integral and expand the difference of products one factor at a time. Fubini and the same substitution bound the distance between $a*b$ and $c*d$ by
$$
\|a-c\|_1\|b\|_1+\|c\|_1\|b-d\|_1.
$$
Writing $e=\|f-g\|_1$, inversion and complex conjugation preserve this distance. Since $\|f\|_1\le 1+e\le 2$, the resulting error is at most $3e<\delta$. This estimate only needs integrability of the comparison kernel.
