# Proof of the induction parameter formula on a Cartan sum

At the parabolic regular element, project the ambient enveloping center
to the complex Levi center along the nilradical. The character is the
composition of this projection, specialization of the split factor at
\(\nu+\rho_P\), and the inducing character. The transported Verma
congruence identifies its parameter as \(\Lambda_\sigma+\nu\).

Evaluation at the identity of smooth equivariant sections kills the
nilradical ideal and intertwines the specialized Levi action with the
inducing action. Inner type extends the scalar identity from evaluation
at the identity to evaluation at all compact translates. The injective
smooth comparison then gives the scalar action on the Harish-Chandra
space of the Hilbert induction.

The sign follows from the covariance
\(F(gman)=a^{-(\nu+\rho_P)}\sigma(m)^{-1}F(g)\) and left translation
by the inverse group element. For example, with \([h,e]=2e\) and
\([e,f]=h\) in \(\mathfrak{sl}_2\), the Casimir
\(\tfrac12 h^2+ef+fe\) is congruent to \(\tfrac12 h^2-h\) modulo
the right ideal \(eU\). At the mirror Verma weight \(\nu(h)+1\),
its value is \(\tfrac12\nu(h)^2-\tfrac12\).

The parameter comparison follows Knapp, *Representation Theory of
Semisimple Groups* (1986), Proposition 8.22 and (8.34)–(8.36),
printed p. 225. In the complex general linear case, the module
`Langlands.Archimedean.ComplexPrincipalSeriesInfinitesimalCharacter`
uses the inverse coordinate convention, with left covariance and
right translation, to establish scalar action.
