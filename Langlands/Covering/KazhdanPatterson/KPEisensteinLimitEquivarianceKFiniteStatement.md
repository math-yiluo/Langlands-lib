# Equivariance of normalized limits on compact-finite sections

`KPEisensteinLimitEquivarianceKFiniteStatement` states a translation identity
for the Eisenstein series on the Hilbert-symbol cover of \(GL_r(\mathbb A_K)\).
It uses the same cover, rational splitting, local topologies and injective
character of \(\mu_n(K)\) as `KPEisensteinLimitEquivarianceStatement`.
The module states the identity without proving it.

## Sections and continuation

`KPEisensteinLimitEquivarianceKFiniteProperties` formulates the identity for
cover data \(D\) with projection \(p\) and rational lift \(\sigma\). Fix a
character \(\omega\) satisfying `IsKPEisensteinCharacter` and a real exponent
\(l\) satisfying `IsKPEisensteinExponent`. Let \(S\) consist of those members
of `kpEisensteinSections` whose right translates by the full inverse image of
the standard archimedean compact subgroup span a finite-dimensional complex
vector space. This uses `IsInfiniteSubgroupFinite` with `kpCoverProjection D`
and `kpArchimedeanCompact K r` as in `KPCoverEisensteinInstance`.

Write \(E(\nu,f)(g)\) for `Eis ν f g`. The hypotheses on the continuation are

* When every consecutive gap of \(l+\operatorname{Re}\nu\) exceeds one,
  \(E(\nu,f)\) equals `kpEisensteinSeries` of \(F_\nu\) for every \(f\in S\)
  and every flat family \(F\) through \(f\) in the sense of `IsFlatBorelFamily`.
* For each \(f\in S\) and every cover element \(g\), the function
  \(\nu\mapsto E(\nu,f)(g)\) is meromorphic on \(\mathbb C^r\) with a common
  open dense set \(U\) of holomorphy, as specified by `IsMeromorphicOn`.

## Normalization and translation

Suppose \(l+\operatorname{Re}\nu_0\) is strictly decreasing. Let \(a\) be
holomorphic at \(\nu_0\). For each \(f\in S\) and every \(g\), assume that
\(a(\nu) E(\nu,f)(g)\) on \(U\) near \(\nu_0\) agrees with a function
holomorphic at \(\nu_0\) with value \(N(f)(g)\) there. Both \(E\) and \(N\)
take inputs in the ambient space of functions on the cover. The hypotheses
only specify their behavior on \(S\).

For any \(f,f'\in S\), flat families \(F,F'\) through them and **any** cover
element \(h\), the assertion is
\[
  F'_{\nu_0}=R(h)F_{\nu_0}\quad\Longrightarrow\quad N(f')=R(h)N(f),
  \qquad R(h)\phi(g)=\phi(gh).
\]
The relation between the two families is required only at \(\nu_0\).
There is no assumption that right translation preserves the entire space
of compact-finite sections.

## Origin

The model is the equivariance of the exceptional residue in Kazhdan and
Patterson, *Metaplectic forms*, §II.1, p. 113. At \(\nu_0=0\), flat families
specialize to their initial sections, so this implication gives the form of
that translation identity when the residue is realized by a holomorphic
normalization on \(S\). The general point and scalar factor come from
`KPEisensteinLimitEquivarianceProperties`. Restricting the two continuation
hypotheses as well as the normalization and translation to \(S\) allows the
statement to apply when the continuation is given only for compact-finite
sections. Consequently the smooth formulation alone does not immediately
imply this one.
