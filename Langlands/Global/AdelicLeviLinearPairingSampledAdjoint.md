# Sampled adjunction on a fixed compact Levi slice

The module `Langlands.Global.AdelicLeviLinearPairingSampledAdjoint` proves the
adjunction of the Levi enveloping centre for finite weighted sums of one-factor
truncated pairings on a single compact slice. The hypothesis is that these sums are
unchanged when all differentiated inputs are translated on the right together.

Throughout, \(G\) is a connected reductive group over a number field \(F\) with a
maximal split torus \(T\), \(\nu\) is a generic cocharacter, \(D\) is relative root
reflection data, \(K\) is a compact subgroup of \(G(\mathbb A)\) in good position for
the minimal parabolic (`IsIwasawaCompact`), the real-linear restriction
\(X_F(P_0)\otimes\mathbb R\to X_F(T)\otimes\mathbb R\) is bijective, \(\rho\) is a
matrix representation of size \(N\), and \(G\) is smooth of relative dimension \(d\). The
standard parabolics come from `StandardParabolicFamily.ofMaximalSplitTorus`. For a set
\(P\) of simple roots, \(M = M_P\) is the Levi of \(Q_P\), \(\iota : M(\mathbb A)\to
G(\mathbb A)\) is the Levi inclusion, \(j_\infty : M(F_\infty)\to G(\mathbb A)\) is its
infinite part, \(U(\mathfrak m)\) and \(Z(\mathfrak m)\) are the enveloping algebra of
\(M(F_\infty)\) and its centre, and \(z\mapsto z^*\) is `adelicCenterAdjoint`. A function
is called automorphic when it satisfies `IsAutomorphicOn` for \(Q_P\), the infinite part
\(K_\infty\) of \(K\) and \(\rho\).

## Definitions

`translatedLeviEnvelopingOperator P g a` is the element of the enveloping algebra of
\(G(F_\infty)\) obtained from \(a\in U(\mathfrak m)\) by pushforward along \(M\to G\)
(`pointEnvelopingMap`) followed by conjugation by the inverse of the infinite part of
\(g\) (`adelicEnvelopingConjugation`).

`translatedLeviEnvelopingExtension hφ g a` applies the right derivative by that element
to every infinite slice of the smooth function \(\varphi\) and evaluates
(`adelicSliceOperatorValue`). By `adelicSliceOperatorValue_translatedLeviRestriction`,
its values at \(\iota(m)g\) are the right derivative by \(a\) of
\(m\mapsto\varphi(\iota(m)g)\).

## Statement

`exists_relativeLeviLinearPairing_sampledAdjoint`. Assume that \(P\) consists of simple
roots, \(K\) is maximal compact, \(\rho\) is a closed embedding (`IsClosedSubgroup`) and
\(N>0\). Then there is \(c\in\mathbb R\) with the following property. Let \(I\) be a
finite index set, \(w_j\in\mathbb C\) and \(T_j\) truncation parameters with
\(\alpha(T_j)>c\) for all \(j\) and all simple roots \(\alpha\). Let
\(\varphi,\psi,\varphi',\psi'\) be automorphic and \(z\in Z(\mathfrak m)\), with
`HasLeviCentreLeftAction` for \(z\), \(\varphi\), \(\varphi'\) and for \(z^*\), \(\psi\),
\(\psi'\) along \(j_\infty\). Thus \(\varphi'\) is \(\varphi\) differentiated by \(z\)
through left increments along \(M(F_\infty)\), and likewise \(\psi'\) for \(z^*\). For
\(k\in K\) and \(s\in M(\mathbb A)\) write
\[
  \operatorname{tr}_T(u,v;k,s)=\int_{M(F)\backslash M(\mathbb A)^1}
    \Lambda^{T,P}\bigl(u(\,\cdot\,t^{-1})\bigr)(\iota(m)k)\,
    \overline{v(\iota(m)kt^{-1})}\,dm,\qquad t=k^{-1}\iota(s)k,
\]
(`relativeLeviFullRightTranslatedLinearPairing`). Assume that for every \(k\in K\), all
\(a,b\in U(\mathfrak m)\) and every \(s\in M(\mathbb A)\), with \(u\) and \(v\) the
extensions `translatedLeviEnvelopingExtension` of \(\varphi\) by \(a\) and of \(\psi\)
by \(b\) at \(k\),
\[
  \sum_j w_j\operatorname{tr}_{T_j}(u,v;k,s)=\sum_j w_j\operatorname{tr}_{T_j}(u,v;k,1).
\]
Then for every \(k\in K\)
\[
  \sum_j w_j\operatorname{tr}_{T_j}(\varphi',\psi;k,1)
    =\sum_j w_j\operatorname{tr}_{T_j}(\varphi,\psi';k,1),
\]
where at \(s=1\) the pairing is `relativeLeviRightTranslatedLinearPairing`.

## Proof

The Levi \(M\) is connected reductive, with the intrinsic root data of the family,
relative root reflection data from `relativeRootReflectionExistence`, the projected
compact subgroup (`projectedLevi_isIwasawaCompact`), the restriction of \(\rho\) to
\(M\), which is again a closed embedding, and a norm-one Lie atlas
(`exists_normOneLieAtlas`). The constant \(c\) is the one given for \(M\) by
`exists_normOneSingleTruncation_sampledAdjoint`. The simple roots of the intrinsic data
of \(M\) are those of \(P\), so the hypothesis on the \(T_j\) transfers.

Fix \(k\in K\). For \(\theta\in\{\varphi,\psi\}\) the restriction
\(m\mapsto\theta(\iota(m)k)\) is automorphic on \(M\)
(`exists_leviCompact_isAutomorphicOn_slices`). It is therefore a smooth rational
function with uniform polynomial growth (`adelicAutomorphicUniformGrowth`,
`hasAdelicUniformModerateGrowth_iff`). Its derivative by \(a\) is the restriction of the
extension of \(\theta\) by \(a\). The extensions are automorphic on \(G\)
(`IsAutomorphicFunctionOn.envelopingSliceOperator` with
`automorphicFunctionUniformGrowth`). By
`relativeLeviFullRightTranslatedLinearPairing_eq_intrinsic`, every pairing above is the
norm-one single-truncation pairing on \(M\) of the right translated restrictions
(`normOneSingleTruncationKernel`). Taking \(s\) to be the inverse of an infinite point
turns the translation hypothesis into the hypothesis of
`exists_normOneSingleTruncation_sampledAdjoint`. Finally,
`HasLeviCentreLeftAction.rightEnveloping_on_slice` identifies the restriction of
\(\varphi'\) with the right derivative by \(z\) of the restriction of \(\varphi\), and the
restriction of \(\psi'\) with that by \(z^*\) of the restriction of \(\psi\). The norm-one
adjunction then gives the identity.

## Provenance

This is one step in the deduction of adjointness of \(Z(\mathfrak m)\) for Lapid's
regularized Levi integral from invariance under right translation, as described in the
provenance of `Langlands.Global.AdelicLeviRegularizedPairingCentreAdjointStatement`.
The reduction to a fixed compact slice and to finite weighted sums of single-truncation
pairings is the form used in the Library.
