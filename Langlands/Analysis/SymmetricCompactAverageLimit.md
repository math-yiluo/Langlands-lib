# Limits for reflected compact averages

Let \(E\) be a normed additive commutative group and \(K\) a compact topological
space with a finite Borel measure \(\nu\) positive on every nonempty open set.
For each \(z\in E\), let \(\psi_z:K\to E\) and \(w_z:K\to\mathbb R\) be continuous.
Assume the weights are strictly positive, \(\int_K w_z\,d\nu=1\), and \(z\) lies
in the image of \(\psi_z\). The weighted law of \(-\psi_z\) agrees with that of
\(\psi_{-z}\) when tested against continuous nonnegative functions.

`SymmetricCompactAverageLimitStatement` says that the functions
\(y\mapsto v(X+y)-v(X)\) converge uniformly on each compact subset of \(E\) to zero
along a filter on \(X\) under two assumptions. Their increments have a common
bound \(|v(x+y)-v(x)|\le q(y)\) with \(q(y)\to0\) as \(y\to0\). For each
fixed \(x,z\), the logarithm of
\[
\int_K w_z(k)\exp\bigl(v(X+x+\psi_z(k))-v(X+x)\bigr)\,d\nu(k)
\]
tends to zero along the filter.

The proof uses the closed class of functions \(f\) with \(f(0)=0\) and the given
increment bound. This class is compact in the product of the intervals
\([-q(y),q(y)]\). The modulus gives equicontinuity, so pointwise convergence
there gives uniform convergence on compact sets by Ascoli's theorem. The
logarithm of a positive-weight exponential integral is Lipschitz with constant
one for uniform differences of the integrands' exponents. This gives
continuity of the log averages on the compact class and shows that each
cluster point satisfies the exact average identities.

The compact class satisfying the exact identities is preserved by normalized
translation. In any nonempty compact translation-invariant subclass, the
maximizers at a fixed point form another translation-invariant subclass. To
see this, subtract the harmonic identity at the fixed point from the harmonic
identity at zero multiplied by the exponential of the maximum. The resulting
integral is zero and its integrand is continuous and nonnegative. Strict
positivity of the weights and full support of the measure make the integrand
vanish on each kernel image. These images cover \(E\).

A minimal nonempty compact translation-invariant subclass of the maximizers
therefore has constant evaluation at each point, so it consists of one
function. That function is additive by translation invariance. The opposite
weighted laws give mean zero for the nonnegative expression
\(\exp(f(y))+\exp(-f(y))-2\). Positivity and the kernel images force \(f=0\).
Every evaluation maximum is thus zero. Applying the same upper bound to the
translate by \(x\) at \(-x\) gives the lower bound. This leaves zero as the
only cluster point, yielding the asserted convergence.

This is a compactness argument for limits of spherical product identities.
Knapp, *Representation Theory of Semisimple Groups* (1986), §VII.8,
(7.45), p. 186, gives the spherical product identity motivating the averages.
The identity follows from the one-dimensional space of compact-fixed vectors
and the spherical coefficient formula in Wallach, *Real Reductive Groups I*
(1988), §3.6.1.
