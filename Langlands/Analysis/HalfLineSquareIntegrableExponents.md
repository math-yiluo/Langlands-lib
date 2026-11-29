# Square-integrable exponential polynomials on a half-line

`HalfLineSquareIntegrableExponentsStatement` concerns a finite sum
\(F(t)=\sum_{i\in S} e^{t z_i}p_i(t)\) with distinct complex exponents \(z_i\)
on \(S\) and complex polynomials \(p_i\). If \(F\) is square integrable for
Lebesgue measure on \((b,\infty)\), with \(b\) any real number, then
\(\operatorname{Re}(z_i)<0\) for every \(i\in S\) with \(p_i\ne 0\).
`halfLineSquareIntegrableExponents` proves this statement.

If a continuous complex function satisfies \(f(t+h)=r f(t)\) with \(h>0\) and
\(|r|\ge 1\), the squared norm on a translated half-line is at least its
squared norm on the original half-line. Finiteness of the integral forces the
squared norm to vanish on each initial interval of length \(h\). Continuity
gives pointwise vanishing on those intervals. The translation equation then
gives vanishing at every real argument, since \(r\ne 0\). The proof inducts
on the generalized eigenfunction's annihilating power, using that forward
translation preserves \(L^2\) on \((b,\infty)\).

The quotient of continuous functions by the square-integrable functions on
the half-line inherits the forward translation operator. Images of summands
with distinct generalized eigenvalues belong to independent subspaces of the
quotient. A square-integrable sum therefore has square-integrable summands.

In the exponential-polynomial case, take
\(h=\pi/(1+\sum_{i\in S}|\operatorname{Im}(z_i)|)\). The arguments \(h z_i\)
have imaginary parts in \((-\pi,\pi)\), where the complex exponential is
injective. Subtracting \(e^{h z_i}\) times a summand from its translate
replaces its polynomial by \(e^{h z_i}(p_i(t+h)-p_i(t))\).
This difference is zero or has smaller degree, so the summand is a
generalized eigenfunction with eigenvalue \(e^{h z_i}\). A nonzero polynomial
gives a nonzero summand because a polynomial vanishing at every real number
is zero. The eigenvalue norm bound gives
\(e^{h\operatorname{Re}(z_i)}<1\), hence the claimed strict inequality.

These arguments implement the analytic step of Mœglin–Waldspurger,
*Spectral Decomposition and Eisenstein Series* (1995), §I.4.11, printed p. 77.
The source uses this test after restricting the normalized maximal-parabolic
constant term to a real split ray. The registered source is
`moeglin-waldspurger-1995-upper-bounds-constant-term`,
SHA-256 `a72fe12ffc7707cc35e91375a8fc9dc62c35570afbbb061c0e7ff6db99a90d3d`.
