# The Harish-Chandra majorant on the opposite radical

Let \(P\) be a parabolic pair of an inner-type real reductive group \(G\), with
split part \(\mathfrak a\), positive roots \(\Phi^+\), half-sum \(\rho\)
(`ParabolicPair.rho`), group \(M={}^0Z_G(A)\) (`ParabolicPair.zeroLeviSubgroup`,
a real reductive group `P.zeroLevi`) and opposite unipotent radical
\(\overline N\) (`P.coverNbar (MonoidHom.id G)`). Each \(x\in G\) factors as
\(x=k\,s\) with \(k\in K\) and \(s\in Z_G(A)N\); `ParabolicPair.inducingPart`
chooses \(s\), `ParabolicPair.inducingLevi` gives its \(Z_G(A)\)-component, and
for that component \(H_P(x)\in\mathfrak a\) (`ParabolicPair.splitCoord`) and
\(m_P(x)\in M\) (`ParabolicPair.zeroLeviPart`) are its \(\mathfrak a\)-coordinate
and \(M\)-component. For Iwasawa coordinates \(d\) of \(M\),
\(\Xi_M\) is the spherical function `RealReductiveGroup.sphericalXi d` of \(M\).

`OppositeRadicalXiMajorantStatement R` asserts, for \(G\) of inner type: for
every \(P\), every \(d\), every real linear form \(\eta\) on \(\mathfrak a\) with
\(\eta(H_\alpha)>0\) whenever \(\alpha\in\Phi^+\) and \(H_\alpha\in\mathfrak a\) is
trace-dual to \(\alpha\) (`ParabolicPair.IsTraceDual`), every Haar measure
\(\mu\) on \(\overline N\) and every compact \(C\subseteq G\), there is a
\(\mu\)-integrable \(h:\overline N\to\mathbb R\) with

\[
e^{-(\eta+\rho)(H_P(g\bar n))}\,\Xi_M\bigl(m_P(g\bar n)\bigr)\le h(\bar n)
\qquad (g\in C,\ \bar n\in\overline N).
\]

The left side does not depend on the choice of the factorization, because two
choices of \(s\) differ by an element of \(K\cap M\) on the left and \(\Xi_M\) is
left \(K\cap M\)-invariant.

## Origin

For \(C=\{1\}\) this is the convergence of
\(\int_{\overline N}e^{-(\eta+\rho)(H_P(\bar n))}\Xi_M(m_P(\bar n))\,d\bar n\) for
\(\eta\) in the open positive chamber, due to Harish-Chandra: Borel and Wallach,
*Continuous Cohomology, Discrete Subgroups, and Representations of Reductive
Groups*, second edition (2000), Lemma IV.4.2, printed p. 84 (citing
Harish-Chandra), states that \(\int_{\overline N}\Xi_{{}^0M,\nu}(\bar n g)\,d\bar n\)
converges absolutely and uniformly for \(g\) in compact subsets of \(G\), where
\(\Xi_{{}^0M,\nu}(mank)=\Xi_{{}^0M}(m)\,\delta_P(a)^{1/2}a^{\nu}\); their functions are
left covariant, and inverting the group argument passes to the right-covariant
form used here;
Wallach, *Real Reductive Groups I* (1988), Theorem 4.5.6, printed p. 129, gives
the integrability of \(a(\bar n)^{-\rho}\Xi(m(\bar n))\) against a negative
power of \(1+\rho(\log a(\bar n))\), and the proof of Lemma 5.3.1(1), printed
p. 144, combines it with the bound \(a^{-\eta}\le C_q(1+\rho(\log a))^{-q}\).

The uniformity over \(g\in C\) is the form in which the majorant is used for
dominated convergence and differentiation under the integral. It follows from
the case \(C=\{1\}\): writing \(gk=k's'\) with \(s'\) in a compact subset of
\(Z_G(A)N\) for \(g\in C\), \(k\in K\), one has
\(H_P(g\bar n)=H_P(s')+H_P(\bar n)\) and \(m_P(g\bar n)\) equal to
\(m_P(s')\,m_P(\bar n)\) up to \(K\cap M\), and
\(\Xi_M(ym)\le c_\omega\,\Xi_M(m)\) for \(y\) in a compact set \(\omega\subseteq M\).

This file states the property and does not prove it.
