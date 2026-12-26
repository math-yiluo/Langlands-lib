# Continuity of real logarithmic integrals

`polynomialLogIntegral` proves `PolynomialLogIntegralStatement`, a real
parameterized version of Arthur, *The local behaviour of weighted orbital
integrals*, Lemma 6.1 (p. 253). The argument below uses geometric scales
and the discrete estimate `realPolynomialSublevel`.

Fix a parameter \(y\). For every factor choose \(w_i\) where the polynomial
\(p_{y,i}\) does not vanish. Finiteness and continuity give \(\delta>0\)
such that near \(y\) all
\(\|p_{z,i}(w_i)\|\ge (d+1)2^d\delta\), where \(d\) bounds the degrees.
On the fixed compact set \(K\) there are also uniform upper bounds \(A\)
for the amplitude norm and \(M\) for all polynomial norms near \(y\).
These bounds follow by the tube lemma applied over \(K\).

At scale \(r_n=\delta/2^{(d+1)n}\) replace each logarithm by
\[
  L_n(t)=\log(\max(r_n,t))\min(1,t/r_n),\qquad t=\|p_{z,i}(x)\|.
\]
The replacement is continuous and eventually exact at each point,
including \(t=0\) under the convention \(\log 0=0\). On \([0,M]\) it
has absolute value at most \(D(n+1)\) for a fixed \(D\), by monotonicity
of the logarithm on positive arguments and the formula for \(\log r_n\).

Write \(f_n\) for the amplitude times the regularized product with \(k\)
factors. On \(K\) the increment \(f_{n+1}-f_n\) vanishes outside the union
of the sets \(\|p_{z,i}(x)\|<r_n\). On each such set,
\[
  (d+1)(2\cdot 2^n)^d\|p_{z,i}(x)\| < \|p_{z,i}(w_i)\|.
\]
The discrete estimate with evaluation set \(\{w_i\}\) and \(N=2^n\)
therefore bounds the measure of the union by \(C/2^n\), uniformly near
\(y\). On any measurable \(B\subseteq K\) the integral of the norm of
the increment is at most
\[
  2 A (D(n+2))^k C/2^n.
\]
This is summable. The telescoping series gives the asserted integrable
function and allows termwise integration. Each regularized integral
is continuous, again by the tube lemma on \(K\) and finiteness of the
measure of \(B\). The series of integrated increments converges uniformly
on a neighborhood of \(y\), giving continuity at \(y\).
