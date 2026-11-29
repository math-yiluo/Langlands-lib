# Integration along the radical of an Iwasawa decomposition

Let \(E/F\) be a cyclic extension with generator \(\sigma\), with the module
topology on \(E\), and let \(M\) be a standard block Levi of \(G=\operatorname{GL}_n(E)\).
Write \(U\) for its upper unipotent radical and \(K\) for the integral
maximal compact subgroup. `orbitalDescentRadicalHaar` transports
`standardRadicalHaar` from the kernel of the Levi projection to the
subgroup \(U\) of \(G\). Its normalization is \(\mu_U(U\cap K)=1\).

For \(x\in M\), `twistedRadicalFibre` is the continuous map
\[
u\longmapsto (x^{-1}ux)^{-1}\sigma(u).
\]
It satisfies \(u^{-1}x\sigma(u)=x\,\operatorname{twistedRadicalFibre}(x,u)\).

`sigmaOrbitalIntegral_eq_constantTerm_of_radicalPushforward` proves the
integration step in Henniart–Lemaire, II.4.5 (1), printed p. 86. Suppose
\(d\in M\) has regular cyclic norm and its ambient twisted centralizer
lies in \(M\). Use compatible quotient measures from the same centralizer
measure, volume one on the integral points of \(M\), and an arbitrary
ambient Haar measure \(\mu_G\). Assume that for every Levi twisted conjugate
\(x\) of \(d\), the fibre map sends \(\mu_U\) to \(c\,\delta_P(x)^{1/2}\mu_U\)
for a fixed nonnegative scalar \(c\). The theorem gives the orbital integral
of the normalized twisted constant term on \(M\) multiplied by \(\mu_G(K)c\).

`quotientMeasure_eq_smul_iwasawa` gives the ambient quotient measure as a
scaled pushforward of the product of the Levi quotient, \(U\) and \(K\).
`continuous_hasCompactSupport_cyclicTwistedOrbitFunction` shows that the
orbital integrand is integrable, and positivity and finiteness of \(\mu_G(K)\)
give integrability on the product. At a Levi quotient representative \(a\),
the pullback has argument \(k^{-1}x\,\operatorname{twistedRadicalFibre}(x,u)\,\sigma(k)\)
with \(x=a^{-1}d\,\sigma(a)\). Fubini and the supplied pushforward formula
give the normalized constant term by
`normalizedTwistedParabolicConstantTerm_apply_unipotentSubgroup`.
The theorem isolates the measure comparison from the calculation of \(c\).
