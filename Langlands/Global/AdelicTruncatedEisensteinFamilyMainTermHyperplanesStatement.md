# Denominator hyperplanes on the locus of equal central components

`LocalTruncatedEisensteinFamilyMainTermHyperplanesStatement` concerns an
affine connected reductive group \(G\) locally of finite type over a number
field, with maximal split torus \(i : T \hookrightarrow G\), a generic
cocharacter \(\nu\), and relative root reflection data \(D\).
Write \(\Delta_0\) for the corresponding simple relative roots,
\(P_J\) for a standard parabolic and \(M_J\) for its Levi. Take
\(J \subseteq \Delta_0\), \(S \subseteq SQ \subseteq \Delta_0\), and
\(\alpha \in \Delta_0 \setminus SQ\). Put
\(H = \operatorname{levelProjection}_{SQ}(\alpha^\vee)\).

The two imaginary parameters are \(\mathrm{i}e(x)\) and \(\mathrm{i}e'(x')\)
for real linear coordinate equivalences \(e\) on \(P_J\) and \(e'\) on
\(P_{J'}\). The equal-center locus \(Y\) consists of
the pairs for which \(e(x)|_T - e'(x')|_T\) belongs to the real relative root
span. The first parameter is transported by a Weyl conjugation from
\((P_J,M_J)\) to \((P_S,M_S)\), with rational Levi inclusions and a retraction
\(\pi : P_S \to M_S\). For the second parameter the statement allows a
morphism \(c' : M_{S'} \to M_{J'}\) and a morphism
\(\pi' : P_{S'} \to M_{S'}\). Write \(\sigma,\sigma'\) for the resulting
complex parameter maps `weylParameter`.

The set \(Z\) is the zero set of
\[
  \big\langle \sigma(\mathrm{i}e(x)), H_S \big\rangle
  + \overline{\big\langle \sigma'(\mathrm{i}e'(x')), H_{S'} \big\rangle},
\]
where \(H_S\) and \(H_{S'}\) mean evaluation via `toCharacterDual`. The
proposition asserts that \(Y \cap Z\) is closed in the ambient coordinate
space and \(Y \subseteq \overline{Y\setminus Z}\).

The division by projected coroot factors at zero twist comes from the
factorization of the \(J_1\) summands in E. Lapid, *On Arthur's asymptotic
inner product formula of truncated Eisenstein series*, Clay Math. Proc. 13
(2011), §7, printed p. 324. The statement formalizes the denominator exclusion
on the equal-center locus. With the second parameter set to zero, the first
can be chosen by transporting the ambient fundamental weight indexed by
\(\alpha\) back to \(P_J\). The projection indexed by \(SQ\) preserves the
pairing with this weight, so the resulting point of \(Y\) has nonzero factor.
