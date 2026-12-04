# Full Levi right translates in the one-factor pairing

The module `Langlands.Global.AdelicLeviLinearPairingCentralTranslation` extends the
right-translation comparison of `Langlands.Global.AdelicLeviLinearPairingTranslation`
from norm-one Levi elements to arbitrary elements of \(M_P(\mathbb A)\), when the central
exponents of the two inputs cancel.

The setting is that of `Langlands.Global.AdelicLeviLinearPairingTranslation`. In
addition, \(\Lambda_M^T\) denotes Arthur's truncation `truncation` on the Levi \(M_P\),
taken with the intrinsic root data of the family, relative root reflection data \(D_M\)
of \(M_P\), the projected compact subgroup (`projectedLevi_isIwasawaCompact`) and the
bijective restriction for \(M_P\). The canonical split centre of \(M_P(\mathbb A)\) is
`canonicalSubgroup`, and \(M_P(\mathbb A)\) is the product of its positive split points and
\(M_P(\mathbb A)^1\) (`intrinsicNormOneDecomposition`).

## Definition

`relativeLeviFullRightTranslatedLinearPairing P Tp φ ψ g s`, for \(g\in K\) and
\(s\in M_P(\mathbb A)\), is
\[
  \int_{M_P(F)\backslash M_P(\mathbb A)^1}
    \Lambda^{T,P}\bigl(\varphi(\,\cdot\,t^{-1})\bigr)(\iota_P(m)g)\,
    \overline{\psi(\iota_P(m)g\,t^{-1})}\,dm,\qquad t=g^{-1}\iota_P(s)g .
\]
For \(s\in M_P(\mathbb A)^1\) it is `relativeLeviRightTranslatedLinearPairing`.

## Statements

`relativeLeviFullRightTranslatedLinearPairing_eq_intrinsic`. Let \(P\) be simple and
\(\varphi\) continuous and left invariant under \(U_P(\mathbb A)M_P(F)\). For \(g\in K\) and
\(s\in M_P(\mathbb A)\), the pairing equals
\[
  \int_{M_P(F)\backslash M_P(\mathbb A)^1}
    \Lambda_M^T\bigl(m'\mapsto\varphi(\iota_P(m's^{-1})g)\bigr)(m)\,
    \overline{\psi(\iota_P(ms^{-1})g)}\,dm .
\]

`relativeLeviFullRightTranslatedLinearPairing_eq_normOne`. Let \(P\), \(\varphi\) be as
above, and let \(x,x'\) be complex characters of \(P_P\) with \(x+\overline{x'}=0\) such
that \(\varphi(\iota_P(a)z)=a^x\varphi(z)\) and \(\psi(\iota_P(a)z)=a^{x'}\psi(z)\) for all
\(a\) in the canonical split centre and all \(z\). Then for \(g\in K\) and
\(\xi\in M_P(\mathbb A)\), the pairing at \(\xi\) equals
`relativeLeviRightTranslatedLinearPairing` at the norm-one component \(s\) of \(\xi\).

`exists_relativeLeviFullRightTranslatedLinearPairing_difference`. Under the hypotheses
of `RelativeLeviLinearPairingTranslationStatement` (labels with the edge test, and for
the inputs continuity, invariance, polynomial-orbit decompositions and integrability of
the fixed-displacement kernels), together with the central character conditions of the
previous statement, the same finite set \(S\not\ni0\) and bound \(d\) work for every
\(s\in M_P(\mathbb A)\):
\(X\mapsto\text{pairing}(T+X;g,s)-\text{pairing}(T+X;g,1)\) lies in `IsPolyExpWithin`
\(S\) \(d\).

## Proof

The intrinsic comparison is `relativeTruncation_eq_truncation_leviSlice`, applied to the
right translate of \(\varphi\) by \(t^{-1}\), together with
\(\iota_P(m)g\,t^{-1}=\iota_P(ms^{-1})g\).

For the norm-one reduction, write \(\xi=a\,s\) with \(a\) positive split central and \(s\)
of norm one. The point \(a\) lies in the centre of \(M_P(\mathbb A)\)
(`RestrictionSplitCentre.canonicalSubgroup_le_center`). So
\(\varphi(\iota_P(m\xi^{-1})g)=a^{-x}\varphi(\iota_P(ms^{-1})g)\), and likewise for \(\psi\).
The scalar leaves the Levi truncation by linearity (`truncation_const_mul`). The product
\(a^{-x}\,\overline{a^{-x'}}\) equals \(a^{-(x+\overline{x'})}=1\)
(`conj_parameterPower`, `parameterPower_add`). The intrinsic comparison at \(\xi\) and
at \(s\) then gives the identity. The difference statement follows from
`relativeLeviLinearPairingTranslation` applied to the norm-one component.

## Provenance

The cancellation of the split centre uses the hypothesis \(x+\overline{x'}=0\) on the
\(A_Q\)-central exponents in
`Langlands.Global.AdelicLeviRegularizedPairingCentreAdjointStatement`. It allows full
archimedean directional curves in the norm-one right-translation comparison of
[M. Zydor, *Periods of automorphic forms over reductive subgroups*,
arXiv:1903.01697v2, Theorem 4.1(4), p. 33](https://arxiv.org/pdf/1903.01697v2#page=33).
