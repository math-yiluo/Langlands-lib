# Integrability of the Harish-Chandra majorant on the opposite radical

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

`OppositeRadicalXiIntegrableStatement R` asserts, for \(G\) of inner type: for
every \(P\), every \(d\), every real linear form \(\eta\) on \(\mathfrak a\) with
\(\eta(H_\alpha)>0\) whenever \(\alpha\in\Phi^+\) and \(H_\alpha\in\mathfrak a\) is
trace-dual to \(\alpha\) (`ParabolicPair.IsTraceDual`), and every Haar measure
\(\mu\) on \(\overline N\) (with the Borel \(\sigma\)-algebra), the function

\[
\bar n\longmapsto e^{-(\eta+\rho)(H_P(\bar n))}\,\Xi_M\bigl(m_P(\bar n)\bigr)
\]

is \(\mu\)-integrable on \(\overline N\) (Mathlib's `MeasureTheory.Integrable`:
almost everywhere strongly measurable with finite integral of the absolute value).

The function does not depend on the choice of the factorization, because two
choices of \(s\) differ by an element of \(K\cap M\) on the left and \(\Xi_M\) is
left \(K\cap M\)-invariant.

## Origin

This is Harish-Chandra's convergence of
\(\int_{\overline N}e^{-(\eta+\rho)(H_P(\bar n))}\Xi_M(m_P(\bar n))\,d\bar n\) for
\(\eta\) in the open positive chamber. Borel and Wallach, *Continuous Cohomology,
Discrete Subgroups, and Representations of Reductive Groups*, second edition
(2000), Lemma IV.4.2, printed p. 84 (citing Harish-Chandra), states that
\(\int_{\overline N}\Xi_{{}^0M,\nu}(\bar n g)\,d\bar n\) converges absolutely,
uniformly for \(g\) in compact subsets of \(G\), where
\(\Xi_{{}^0M,\nu}(mank)=\Xi_{{}^0M}(m)\,\delta_P(a)^{1/2}a^{\nu}\); the case \(g=1\),
after inverting the group argument to pass from their left-covariant functions to
the right-covariant form used here, is this statement. Wallach, *Real Reductive
Groups I* (1988), Theorem 4.5.6, printed p. 129, gives the integrability of
\(a(\bar n)^{-\rho}\Xi(m(\bar n))\) against a negative power of
\(1+\rho(\log a(\bar n))\), and the proof of Lemma 5.3.1(1), printed p. 144,
combines it with the bound \(a^{-\eta}\le C_q(1+\rho(\log a))^{-q}\).

The form uniform over compact sets of left translates is
`OppositeRadicalXiMajorantStatement`; `OppositeRadicalXiMajorantReductionStatement`
asserts that it follows from this statement.

This file states the property and does not prove it.
