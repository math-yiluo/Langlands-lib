# The normalized constant term in left coordinates

`LeviModulusStatement` converts `LeviChart.constantTerm` to the coordinates
used for the compact kernel of real normalized induction. This calculation
is derived from Waldspurger, *La formule des traces locale tordue*,
§5.4, p. 125, definition of \(f_{\tilde P}\). In particular the convention
is the integral of \(\psi(k) f(k^{-1}xuk)\) times the positive square root
of the modulus at \(x\). The page `TraceFormula/Local/ConstantTerm/Basic`
explains the difference with the printed formula in Mœglin and Waldspurger,
vol. I, I.3.1, p. 56.

Let \(P\) be a parabolic pair of a real reductive group \(G\). Take a
`LeviChart` for topological twisted spaces under \(G\) and the full Levi
subgroup \(M\) of \(P\). Assume its embedding of \(M\) into \(G\) is inclusion
and its radical \(U\) is identified with the nilradical subgroup of \(P\)
by a topological group isomorphism preserving ambient elements. Use the
compact subgroup \(K\) of the chart. For a point \(y\) of the Levi space,
write \(\delta=j(y)\), \(d=\delta_P(y)\) for the Haar modulus of
\(\operatorname{Ad}(\delta)\) on \(U\), and \(H(z)\) for `P.splitCoord z`.

For every \(z\in M\),
\[
 \delta_P(zy)=d\exp(2\rho(H(z))).
\]
If a positive power of the automorphism of \(U\) at \(y\) agrees with
conjugation by an element of the zero Levi subgroup, then \(d=1\).
For arbitrary \(d\), in the left chart \(g\mapsto g\delta\),
\[
 f_{\tilde P}(zy)=\frac{\exp(\rho(H(z)))}{\sqrt d}
 \int_{U\times K}\psi(k) f\big((k^{-1}zu\operatorname{Ad}(\delta)(k))\delta\big)
 \,d\nu(u,k).
\]
Indeed, replacing the radical coordinate by its image under
\(\operatorname{Ad}(\delta)\) contributes \(d^{-1}\) in addition to the
normalizing square root. This leaves the character on \(K\) unchanged.

The formula uses the chart's `radicalMeasure` for the two supplied Borel
measures on \(G,M\). The equality holds for all such measures, all
multiplicative maps \(\psi:G\to\mathbb C^\times\) and all complex functions
on the ambient twisted space with the Bochner integral convention. If the
chart has no product Haar measure giving the Iwasawa formula, its
`radicalMeasure` is zero by definition. No assertion of convergence or
of existence of compatible measures is needed for this change of variables.
