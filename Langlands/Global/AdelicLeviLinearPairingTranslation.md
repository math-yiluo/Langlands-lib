# Right translation of the linear truncation pairing on a Levi slice

The module `Langlands.Global.AdelicLeviLinearPairingTranslation` shows that right
translating both inputs of the one-factor truncated pairing by a norm-one Levi element
changes it by a polynomial exponential in the truncation parameter. The exponents lie in
one finite set without zero, and the bound is uniform.

Throughout, \(G\) is connected reductive over a number field \(F\) with a maximal split
torus, a generic cocharacter \(\nu\), relative root reflection data \(D\), a compact
subgroup \(K\) in good position for the minimal parabolic and a bijective real-linear
restriction \(X_F(P_0)\otimes\mathbb R\to X_F(T)\otimes\mathbb R\). For a set \(P\) of
simple roots, \(\iota_P\) is the Levi inclusion of \(M_P\), \(dm\) is
`normOneRationalQuotientHaarMeasure` on \(M_P(F)\backslash M_P(\mathbb A)^1\), and for
\(R\subseteq P\), \(\Gamma_R^1\) and \(\mu_R\) are the rational norm-one parabolic subgroup
of the lower parabolic of \(M_P\) indexed by \(R\) and the Haar quotient measure.

## Definition

`relativeLeviRightTranslatedLinearPairing P T₂ φ ψ g s`, for \(g\in K\) and
\(s\in M_P(\mathbb A)^1\), is
\[
  \int_{M_P(F)\backslash M_P(\mathbb A)^1}
    \Lambda^{T_2,P}\bigl(\varphi(\,\cdot\,t^{-1})\bigr)(\iota_P(m)g)\,
    \overline{\psi(\iota_P(m)g\,t^{-1})}\,dm,\qquad t=g^{-1}\iota_P(s)g .
\]

## Statement

`RelativeLeviLinearPairingTranslationStatement`, proved as
`relativeLeviLinearPairingTranslation`. Let \(P\) be simple. For each \(R\subseteq P\)
let \(\lambda_{R,j}\) (\(j<k_R\)) and \(\lambda'_{R,j}\) (\(j<k'_R\)) be complex character
parameters of \(P_R\) satisfying `HasRegularRelativePairLabels` relative to \(P\), and fix
\(n\). Then there are a finite set \(S\) with \(0\notin S\) and \(d\in\mathbb N\) with the
following property. Let \(T\) be a truncation parameter and \(\varphi,\psi\) continuous and
left invariant under \(U_P(\mathbb A)M_P(F)\), with \(\varphi_{Q_R}=\sum_jf_{R,j}\) and
\(\psi_{Q_R}=\sum_jf'_{R,j}\) for functions with `HasPolynomialOrbit` for \(Q_R\), their
label and degree \(n\), for every \(R\subseteq P\). Let \(g\in K\), and assume that
`relativeLeviGammaTranslateKernel` \(R\), \(P\), \(T\), \(\varphi\), \(\psi\), \(g\), \(1\),
\(X\) is \(\mu_R\)-integrable for every \(R\) and \(X\). Then for every
\(s\in M_P(\mathbb A)^1\) the function
\[
  X\mapsto\text{pairing}(T+X;g,s)-\text{pairing}(T+X;g,1)
\]
lies in `IsPolyExpWithin` \(S\) \(d\). The set \(S\) and the bound \(d\) depend only on \(P\),
the labels and \(n\).

## Proof

The Library theorem `leviRightTranslatePeriod`, the two-height expansion of the
truncation, writes the pairing at \(T+X\) and \(s\) as
\(\sum_{R\subseteq P}\int_{\Gamma_R^1\backslash M_P(\mathbb A)^1}\) of
`relativeLeviGammaTranslateKernel` at \(s\) and \(X\).
`relativeLeviGammaTranslateDifference_isPolyExpWithin` gives for each \(R\) a bound \(d_R\)
for the difference of the \(R\)-th terms at \(s\) and at \(1\), with exponents in
`properRelativeGammaExponents`. The proof takes for \(S\) the union of these finite sets
(`properRelativeGammaExponents_finite`), which omits zero by
`zero_notMem_properRelativeGammaExponents`, and \(d=2^{|P|}\sum_Rd_R\).

## Provenance

This formalizes the comparison of the purely polynomial parts before and after right
translation in [M. Zydor, *Periods of automorphic forms over reductive subgroups*,
arXiv:1903.01697v2, Theorem 4.1(4), p. 33](https://arxiv.org/pdf/1903.01697v2#page=33).
