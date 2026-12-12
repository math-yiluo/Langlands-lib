# The uniform majorant on the opposite radical from its integrability

`OppositeRadicalXiMajorantReductionStatement R` is the implication

\[
\texttt{OppositeRadicalXiIntegrableStatement } R\;\Longrightarrow\;
\texttt{OppositeRadicalXiMajorantStatement } R .
\]

With the notation of those two statements (a parabolic pair \(P\) of an
inner-type group \(G=KZ_G(A)N\), \(M={}^0Z_G(A)\), \(H_P\), \(m_P\), \(\Xi_M\), and
\(\eta\) in the open positive chamber of \(\mathfrak a^*\)): if
\(f(\bar n)=e^{-(\eta+\rho)(H_P(\bar n))}\,\Xi_M(m_P(\bar n))\) is integrable for
every Haar measure on \(\overline N\), then for every compact \(C\subseteq G\) one
integrable \(h\) on \(\overline N\) satisfies
\(e^{-(\eta+\rho)(H_P(g\bar n))}\,\Xi_M(m_P(g\bar n))\le h(\bar n)\) for all
\(g\in C\) and \(\bar n\in\overline N\).

## Origin

Borel and Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, second edition (2000), Lemma IV.4.2,
printed p. 84, asserts the convergence of the integral over \(\overline N\)
uniformly for the group argument in a compact set. The passage from a single
point to a compact set is the standard argument: for \(g\in C\) and \(k\in K\)
write \(gk=k's'\) with \(k'\in K\) and \(s'\in Z_G(A)N\); the elements \(s'\) stay
in a compact subset of \(Z_G(A)N\). Then \(H_P(g\bar n)=H_P(s')+H_P(\bar n)\),
\(m_P(g\bar n)\) equals \(m_P(s')\,m_P(\bar n)\) up to a left factor in \(K\cap M\),
and \(\Xi_M(ym)\le c_\omega\,\Xi_M(m)\) for \(y\) in a compact subset \(\omega\) of
\(M\), so a constant multiple of \(f\) is a uniform majorant.

This file states the implication and does not prove it.
