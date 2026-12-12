# Flat Borel constant terms through compact-finite sections

`KPExceptionalFlatConstantTermHolomorphyKFiniteProperties` restricts
`KPExceptionalFlatConstantTermHolomorphyProperties` from
`KPExceptionalConstantTermReduction` to sections whose right translates by
the inverse image of the standard archimedean compact subgroup span a
finite-dimensional complex vector space. The inverse image is taken under
`kpCoverProjection D`, with the compact subgroup `kpArchimedeanCompact K r`
embedded at the infinite places. The sections remain functions on the whole
cover. `KPExceptionalFlatConstantTermHolomorphyKFiniteStatement` specializes
this property to the number field cover built from the Hilbert symbol, with
its rational splitting and an injective character of the kernel.

Let \(\omega\) be an exceptional Eisenstein character with real exponent
\(l\). For each \(i<j\), take a root power Hecke character and its completed
L-function \(\Lambda_{ij}\). Suppose \(C\) is analytic at zero and, near zero
where all the indicated factors are analytic, satisfies
\[
 C(\nu)=\left(\prod_{i<j}\Lambda_{ij}(n(\nu_i-\nu_j))\right)^{-1}.
\]
For each compact-finite section \(f\) there is one neighborhood \(W\) of zero.
For each cover element \(g\) there is a function \(H\) holomorphic on \(W\).
Take any scalar function \(\psi\) meromorphic with open dense domain \(V\) in
the sense of `IsMeromorphicOn`. Assume that on the part of \(V\) where
\(l+\operatorname{Re}\nu\) is dominant it equals the Borel constant term at
\(g\) of the Eisenstein series for `flatBorelFamily` through \(f\). Then
\(C(\nu)\psi(\nu)=H(\nu)\) on all of \(W\cap V\). Thus \(W\) works for all
\(g\), and the same \(H\) at a given \(g\) works for all such \(\psi,V\).

This formulation is a direct specialization of the unrestricted assertion.
Its origin is the Weyl sum of Kazhdan and Patterson, *Metaplectic forms*,
§II.1, Proposition II.1.2, p. 110, and the normalization calculation on
p. 114. The restriction singles out the sections for which
`KPCoverIntertwiningMeromorphicContinuation` expresses each continued
intertwiner as a finite sum of fixed sections with meromorphic coefficients.
The assertion compares scalar continuations without requiring a choice of
continuation of the Eisenstein series itself.
