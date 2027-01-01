# Laplace poles of exponential polynomials

`IsHalfLineLaplaceContinuation u L` requires a meromorphic function on the complex plane that agrees, in some open right half-plane, with the convergent integral

$$
L(w)=\int_0^\infty e^{-wt}u(t)\,dt.
$$

This module derives a pole count for scalar height profiles from `expPolynomial` and the monomial integral `Langlands.Global.integral_Iic_pow_mul_cexp`. The half-line and sign convention place the pole of $e^{tz}$ at $w=z$.

For a finite set $r\subset\mathbb C$ and a family of complex polynomials $p_z$, take $u(t)=\sum_{z\in r}e^{tz}p_z(t)$. The function `expPolynomialLaplace` is the sum over $z\in r$ of `laplacePrincipalPart`, given by

$$
\sum_{k=0}^{\deg p_z}\frac{[X^k]p_z\ k!}{(w-z)^{k+1}}.
$$

The expression for a zero polynomial is zero. As usual in Lean, division is totalized and orders are computed using punctured neighborhoods.

`expPolynomialLaplace.continuation` reflects the monomial integral on the negative half-line and cancels the two signs $(-1)^k$. For $\operatorname{Re}(w-z)>0$ the resulting integral is nonzero, hence the monomial integrand is integrable. Linearity over the two finite sums gives convergence and the formula for real parts above a common bound for the rates. The rational summands are meromorphic everywhere.

If $p_z\ne0$ has degree $n$, multiplying its principal part by $(w-z)^{n+1}$ gives a polynomial whose value at $z$ is the leading coefficient times $n!$. This proves that the order is $-(n+1)$. Other rates are distinct from $z$ and give analytic summands there, so `expPolynomialLaplace.order` gives the same order for the sum. Finally `IsHalfLineLaplaceContinuation.order_eq` propagates infinite order of the difference of two continuations from a point of their common half-plane to the entire connected plane. `IsHalfLineLaplaceContinuation.order_of_expPolynomial` therefore gives the same pole order in any continuation. The proof uses the meromorphic identity principle and assumes no bound on the collection of rates across different functions.
