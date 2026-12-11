# The differential and Jacobian of exponential coordinates

The differential of the Lie group exponential, transported to the
identity by right translation, is
\(\int_0^1\exp(t\,\operatorname{ad}X)\,dt\). Its determinant is the
signed exponential Jacobian. The Jacobian is smooth, equals one at
zero, and is positive in a neighbourhood of zero.

The proof applies the right-translated product rule to the identity
\(\exp((t+s)X)=\exp(tX)\exp(sX)\) as a function of \(X\). The derivative
with respect to \(X\) of \(\exp((t+s)X)\), transported to the identity,
is the sum of those for \(\exp(tX)\) and for \(\exp(sX)\), with the latter
acted on by \(\operatorname{Ad}(\exp(tX))\). Since the derivative of
the exponential at zero is the identity, the difference quotient in
time gives this adjoint action. The fundamental theorem of calculus
and the adjoint one-parameter subgroup formula give the integral.
