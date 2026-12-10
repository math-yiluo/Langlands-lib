# Spherical decay on Cartan shells

For a decay rate \(0<c<1\), `CartanShellDecayStatement` requires a
constant \(D\ge 0\) such that \(\Xi(g)\le D e^{-cj}\) on every shell
`cartanShell α j`. The shells use the closed chamber \(\alpha_i(H)\ge0\)
in the split Lie algebra of \(^{0}G\), with \(j\le\rho(H)\le j+1\).
`cartanShellDecay` proves the property for an inner-type group when
the \(\alpha_i\) arise from a joint nilpotent eigenbasis, all
\(\alpha_i\) are positive on the defining direction, and shell zero
is compact.

For each vector \(Y\) in the split Lie algebra of \(^{0}G\) with
\(\alpha_i(Y)\ge0\) and \(0\le \rho(Y)\le1\), the inverse Cartan
factorization recovers \(Y\) from \(\exp(Y)\) in shell zero.
Its image in the Lie algebra is compact over the full shell. Taking
the preimage along the closed split subspace inclusion gives a
compact set of step vectors. It contains \(H/(j+1)\) for each \(H\)
representing a point of shell \(j\).

On the chamber shifted by \(t\) times the defining direction, each
\(\alpha_i\) tends uniformly to \(+\infty\) as \(t\) tends to \(+\infty\).
The compact-uniform increment limit for
\(v(X)=\rho(X)+\log\Xi(\exp(-X))\) therefore gives a fixed shift \(T\)
such that moving from \(T+U\) to \(T+U+Y\) increases \(v\) by at most
\(1-c\) for any chamber point \(U\) and any step \(Y\) in the compact
set. Starting at \(T\), take \(j+1\) steps of \(H/(j+1)\).
The global bound on an increment by \(T\) then bounds \(v(H)\) by a
constant plus \((1-c)(j+1)\). Subtracting \(\rho(H)\ge j\), using
inversion and compact bi-invariance, and exponentiating gives the
decay estimate.

`sphericalXiShellBounds` uses the positive restricted root basis and
the Haar volume theorem for these shells to obtain a measurable cover
with both mass growth and decay bounds. The exponential summability
criterion gives `sphericalXiLp`, the \(L^p\) integrability of \(\Xi\)
on \(^{0}G\) for each \(p>2\).
