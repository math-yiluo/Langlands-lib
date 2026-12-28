# Schwartz profiles on the fixed split centre

Let \(P\) be an adelic discrete model, \(H\) its projected height and
\(z\) the canonical central lift. For an adelic test \(f\) and a height
profile \(\phi\), `CentralProfile.spread` is the function
\[
 g(a)=\phi(H(a))f(a z(-H(a))).
\]
The argument of \(f\) has height zero. For a compactly supported smooth
profile the spread is an adelic test preserving every outside unit
condition of \(f\).

`CentralProfile.Statement` assumes `CentralDiscrete.Statement`,
`HeightFibre.Statement` and `CompactSpectrum.Statement`. For a Schwartz
profile it gives a cut of \(g\) with smooth cutoffs and the same
inheritance of outside units. For the counted discrete spectra of the
canonical action and all the proper source actions, fix any finite level
and place set. Write \(c_j\) for the height-zero coefficient of \(f\)
at the label \(j\). The height function and frequency function of the
cut are
\[
 h_j(X)=c_j\phi(X), \qquad \widehat h_j(p)=c_j\widehat\phi(p).
\]
Fourier inversion holds at every height. The frequency functions are
integrable with summable \(L^1\) norms. For each natural number \(N\)
there are summable bounds \(w_j\) for
\((1+\|p\|)^N|\widehat h_j(p)|\), uniform in \(p\). The height series
is summable at every \(X\).

This is a special case of the estimates sought in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.7.3,
pp. 1231–1233, especially (4) and (7). The calculation uses the
normalized discrete coefficients of the Library. It applies to a
Schwartz profile times a fixed compact restriction. Identifying such
profiles in a given archimedean epsilon insertion is a separate step.
