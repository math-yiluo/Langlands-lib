# The infinitesimal character of normalized induction

`inducedInfinitesimalCharacter` applies the reduction theorem to the
zero-Levi Lie algebra and smooth induction comparisons, the split Cartan
theorem, root reflection group finiteness, the Harish-Chandra isomorphism,
and separation of finite orbits by invariant evaluations. The reduction
constructs the Cartan sum \(\mathfrak h=\mathfrak a\oplus\mathfrak t\).
The fixed-Cartan comparison yields the parameter
\(\Lambda_\sigma+\nu\) on this sum. Equal evaluations on the invariant algebra
give the orbit criterion. Each Weyl translate restricts to at most one
possible exponent on \(\mathfrak a\), giving the bound by the order of the
absolute Weyl group.

The inducing sections satisfy
\(F(gman)=a^{-(\nu+\rho_P)}\sigma(m)^{-1}F(g)\), and left translation
acts by \(g_0\cdot F(g)=F(g_0^{-1}g)\). Differentiating at the identity
therefore gives \(+(\nu+\rho_P)(H)F(1)\) for \(H\in\mathfrak a\).
The shift in the Cartan projection cancels the \(\rho_P\) term.

For example, for the upper triangular parabolic in \(SL_2(\mathbb R)\),
take the usual generators \(h=\operatorname{diag}(1,-1), e, f\), with
\([e,f]=h\) and \(\rho_P(h)=1\). Modulo the right ideal \(eU\) of
\(U=U(\mathfrak{sl}_2(\mathbb C))\), the Casimir
\(\tfrac12h^2+ef+fe\) is congruent to \(\tfrac12h^2-h\).
On the right Verma weight \(\nu(h)+1\) this gives
\(\tfrac12\nu(h)^2-\tfrac12\). Inversion relates the covariance and
translation conventions to the left covariance and right translation
in `ComplexPrincipalSeriesInfinitesimalCharacter` for
\(GL_n(\mathbb C)\), where the conclusion is scalar action of the center.

The parameter calculation and the role of absolute Weyl orbits follow
Knapp, *Representation Theory of Semisimple Groups* (1986),
Propositions 8.20 and 8.22 and (8.33)–(8.36), printed pp. 224–225.
