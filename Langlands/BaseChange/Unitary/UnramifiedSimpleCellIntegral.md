# The simple intertwining integral off the identity cell

`UnramifiedSimpleCellIntegral` states a finite expansion for a simple
reflection with level representative \(n\). Fix a locally constant function
\(F\) on the level \(K\) with \(F(1)=0\). For every unramified character
\(\chi\) and every vector \(f\) of its normalized principal series restricting
to \(F\), the integral
\[
  \int_U f(n^{-1}x)\,dx = \sum_{j=1}^m a_j\chi(t_j)
\]
converges absolutely. Here \(U\) is the intertwining radical, \(U\cap K\)
has volume one, and the same finite list of complex coefficients and torus
points works for all such characters and vectors. Existence of an extension
of arbitrary \(F\) is not asserted.

This statement is derived from the support argument for the intertwiner in
Casselman, *The unramified principal series of p-adic groups I. The spherical
function*, §3, printed p. 397. It applies to the integral before the division
by the spherical scalar in Keys, *Reducibility of unramified unitary principal
series representations of p-adic groups and class-1 representations*, §2,
printed p. 398. The rationale is that vanishing at the identity removes the
boundary of the simple cell. In the compact picture the remaining support
then uses only finitely many local Iwasawa expressions, each contributing a
single character value times a constant. This file states the expansion.
