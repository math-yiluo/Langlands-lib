# Inverse transforms of mixed spectral rows

`Langlands.Stabilization.Local.MixedInversion.Statement` is a Fourier
analysis lemma for the mixed terms in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.7.3,
pp. 1231–1233, especially (4)–(8). It supplies the single-row inverse
integrability needed in `CutSpectrum.Statement`. The translate formula
is an auxiliary deduction from the height expansion of the finite-place
traces.

Let \(A\) be a finite dimensional real inner product space, with Lebesgue
measure. For a summable complex family \(c_j\), arbitrary \(y_j\in A\)
and a Schwartz function \(w\), put
\[
 g(p)=\left(\sum_j c_j e^{2\pi i\langle p,y_j\rangle}\right)w(p).
\]
Both \(g\) and its inverse Fourier transform are integrable. At every
\(X\), the family \(c_j(\mathcal F^{-1}w)(X+y_j)\) sums to
\((\mathcal F^{-1}g)(X)\). The positive sign in the phase fixes the sign
of the translate. The index type can be arbitrary since the coefficients
have countable support.

For the application, assume `PadicTraceBound.Statement`,
`EpsilonBound.Statement` and `FiniteTraceBound.Statement`. Use a finite
family of local tests and sets of unitary representations satisfying
`FiniteTraceBound.Conditions`, and take each local representation from
its specified set. Require that each height phase pulled back to \(A\)
is a character \(p\mapsto e^{2\pi i\langle p,y\rangle}\) for some \(y\).
Assume that at each infinite place the ordinary and epsilon factors
are Schwartz functions on \(A\). For each row and any scalar weight,
the weighted `MixedTrace.row` and its inverse transform are integrable.
This covers the sum over all possible single epsilon insertions, including
those at infinite places. The assertion concerns each row separately.
Summing the inverse integral norms within a spectral label requires
additional control, for instance finiteness of the rows in that label.
