# Differentiating a quadratic exponential in reflection directions

Let $B$ be a positive definite symmetric form on a finite-dimensional real normed space. `IsReflectionList B L` requires a list of distinct nonzero vectors, at most one on each line through zero, such that reflecting any one across the hyperplane orthogonal to any other produces a member of the list up to sign. This includes the empty list. Write $\partial_L$ for `directionWord L`, the right fold of real directional derivatives on complex functions.

## Statement

For such a list of length $m$ and any complex scalar $z$, `ReflectionGaussianStatement` asserts
$$\partial_L\big(e^{zB(x,x)}\big)=(2z)^m\left(\prod_{v\in L}B(v,x)\right)e^{zB(x,x)}.$$

This internal version of the Gaussian differentiation identity is motivated by the discriminant of a root system. The highest degree term after removing the exponential comes from differentiating the exponential at every step. Reflection in any listed wall should change the sign of the operator, since the reflected normal contributes a minus sign and the remaining exchanged pairs contribute positive total sign. Consequently the remaining lower degree polynomial should vanish on all $m$ distinct walls, forcing it to vanish identically. The module states the identity for use in integration by parts with purely imaginary $z$.
