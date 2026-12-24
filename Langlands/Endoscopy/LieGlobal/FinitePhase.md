# The scalar quadratic phase on the finite adeles

Let \(k\) be a number field and let \(\psi\) be a continuous nontrivial
unitary additive character of its adeles that is trivial on \(k\).
Write \(\psi_f(t)=\psi(0,t)\). The function `finiteHalfPhase` is
\[
 q(x)=\psi_f(x^2/2),\qquad x\in\mathbb A_{k,f}.
\]
Here the factor \(1/2\) enters by the rational diagonal embedding.

`FinitePhaseStatement` asserts that compact open additive subgroups of
\(\mathbb A_{k,f}\) contain every compact set in some member and form a
basis at zero. The function \(q\) is a
[character of second degree](../../Theta/WeilIndex/Defs.md) with
self-dual bicharacter \((x,y)\mapsto\psi_f(xy)\). When \(k\) is totally
complex and its adelic quotient is compact, the assertion also gives
\[
 \gamma_{\mathbb A_{k,f}}(q)=1.
\]

This scalar identity is an intermediate step toward the product of Weil
constants used by Waldspurger, *Le lemme fondamental implique le transfert*
(1997), §1.1, p. 154 and §10.11, p. 229. It treats the finite adeles as a
single locally compact group. Passing to the product over individual
finite places requires a factorization of the Gauss integral.
