# Fourier sums for the ambient discrete trace

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.2, p. 1230, (2), uses the integral of a difference of
discrete traces at fixed infinitesimal character. `AmbientFourier.Statement`
concerns the ordinary ambient contribution. It derives its Fourier
expansion at every height from `HeightModulation.Statement` and
`CompactSpectrum.Statement`. The normalization comes from X.5.1,
p. 1206, and the order of the semi-finite expansion from X.5.3,
pp. 1207–1208, especially (v) and the following paragraph. The discrete
counts play the role of the spectral estimates of X.7.3, pp. 1231–1232,
(1)–(4).

Fix a discrete model \(P\) realizing \(d\) on the adelic spectrum \(S\).
Assume counts on the untwisted quotient and the untwisted sources of
the proper terms. Let \(V\) contain the ramified places and let \(g_0\)
have the unit factor outside \(V\). Take any family of adelic tests
\[
 g_p(a)=\exp(-2\pi i\langle H(a),p\rangle)g_0(a).
\]
Write \(T_\nu(p)\) for the trace at infinitesimal character \(\nu\) on
\(g_p\), and \(T(p)\) for the full trace. Both are continuous and
integrable in \(p\), and \(p\mapsto\sum_\nu |T_\nu(p)|\) is integrable.

For every height \(X\), write \(a_{\nu,c}(X)\) for `P.atHeight` on
\(g_0\), with \(c\) an outside Hecke character at level \(K\). Then
\[
 \mathcal F^{-1}T_\nu(X)=\sum_c a_{\nu,c}(X),\qquad
 \mathcal F^{-1}T(X)=\sum_{(\nu,c)} a_{\nu,c}(X).
\]
Both sums are unordered `HasSum` assertions. The second ranges over
the entire product. The comparison with the transferred spectrum and
the estimates for a noncompact proper Levi test are separate steps.
