# DiscreteSeriesCoefficientDecayStatement

`Langlands.RealReductive.DiscreteSeriesCoefficientDecayStatement` states the
order-zero Harish-Chandra Schwartz estimates for a \(K\)-finite matrix
coefficient of an irreducible discrete series modulo the split component
\(A_G\) of a linear real reductive group of inner type. The split component
acts by a continuous scalar character \(\chi:A_G\to\mathbb C^\times\).
The discrete-series condition uses a Haar measure on \(^{0}G=\ker H_G\),
denoted `R.zeroGroup` in Lean.

For any Iwasawa coordinates \(d\), take \(\Xi\) to be `sphericalXi d`
restricted to \(^{0}G\). The length \(\sigma\) is the restriction of
`R.cartanLength`. In Cartan coordinates \(k\exp X\), it is the norm of
\(X\) whose square is the trace of left multiplication by \(X^\dagger X\).
For any two \(K\)-finite vectors \(x,y\) and every real \(r\geq 0\), the
extended nonnegative real seminorm

\[
  \sup_{g\in{}^{0}G}
   \left|\langle x,\pi(g)y\rangle\right|\,\Xi(g)^{-1}
   (1+\sigma(g))^r
\]

is finite. The conclusion uses `Langlands.HarishChandraSchwartz.nu` with
these weights and the coefficient restricted to \(^{0}G\). The exponent
\(r\) is already part of `nu`. This is the order-zero assertion in S6.7
of the real reductive groups design note.

For a connected semisimple group, Harish-Chandra proves in §33, Lemma 65
and its Corollary 1, p. 77, that a \(K\)-finite and infinitesimal-centre-finite
function in \(L^2\) is Schwartz. The order-zero seminorms are part of the
Schwartz space in §9, p. 19. The scalar split action implies irreducibility
of the unitary restriction to \(^{0}G\) by the product decomposition of
\(G\). The discrete-series application uses square integrability of the
coefficients and the infinitesimal character furnished by the criterion
in S6.1.
The formulation for the linear real reductive class uses the passage
through the finite components of \(^{0}G\) and the compact connected centre
of its identity component as described in S6.7.
[Harish-Chandra, *Discrete series for semisimple Lie groups II* (1966)](https://projecteuclid.org/journals/acta-mathematica/volume-116/issue-none/Discrete-series-for-semisimple-Lie-groups-II--Explicit-determination/10.1007/BF02392813.pdf).

Knapp, *Representation Theory of Semisimple Groups* (1986), §VII.11,
p. 198, gives the spherical function \(\Xi\).
