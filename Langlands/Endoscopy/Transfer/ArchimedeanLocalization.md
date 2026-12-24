# Smooth localization of transfer for a single archimedean datum

`Archimedean.LocalizationStatement` gives two criteria for the existence
of a matching auxiliary test. Both apply to the raw orbital integrals and
compatible measures of [ArchimedeanMatching](ArchimedeanMatching.md),
assuming `OrbitalStatement` and `MatchingStatement`. They apply to the
ordinary case by taking the identity twists and trivial source character.

Fix a factor \(b\) satisfying `FactorLaw`, and choose any rational source
and stable target transversals \(R_\delta,T_\delta\) on every strongly
ambient-regular row. Write

\[
 w_f(\delta)=\sum_{p\in R_\delta}
 b_0(\delta,p)\frac{\operatorname{sourceRoot}(p)}
                      {\operatorname{targetRoot}(\delta)} O_p^\omega(f),
 \qquad L_\delta(g)=SO_{\delta,T_\delta}(g).
\]

Here \(b_0\) is the extension by zero. The sum vanishes on an empty row.
The class parameters are `GeometricTransfer.ArchIntegrals.Parameters` of
[ArchTranspose](../GeometricTransfer/ArchTranspose.md), with values in
finite-dimensional real normed spaces \(P,Q\). Write \(s\) for the
source parameter, \(r(\delta)=\mathrm{tgt}(\pi\delta)\) for the parameter
upstairs, and \(n:Q\to P\) for the continuous norm map. In particular,
\(s,r\) are smooth on the groups, \(r\) is constant on stable classes,
and \(s(p)=n(r(\delta))\) at related pairs.

## A fixed test

There exists a smooth auxiliary test matching \(f\) if and only if both
conditions below hold.

* `Bounded` requires a compact set in \(Q\) containing all \(r(\delta)\)
  with \(w_f(\delta)\ne 0\).
* `Germ` at every \(t\in Q\) requires an auxiliary test \(g_t\) such
  that \(L_\delta(g_t)=w_f(\delta)\) whenever \(r(\delta)\) is sufficiently
  close to \(t\). The neighborhood and the test may depend on \(f,t\).

The second condition includes parameters in the closure of the regular
image, even at points that do not themselves label regular rows.

## Localization on both sides

Suppose `CompactOver` holds. For each compact \(K\subset P\), a compact
subset of \(Q\) must contain every \(r(\delta)\) with some related rational
\(p\) satisfying \(s(p)\in K\). Then every source test admits a transfer
if and only if for each \(t\in Q\) there is a neighborhood \(U\) of \(n(t)\)
such that `Germ` at \(t\) holds for all source tests supported in
\(s^{-1}(U)\).

Shelstad, *On geometric transfer in real twisted endoscopy*, §2,
pp. 1924–1926, especially Corollary 2.2, treats compactly supported
transfer and uses boundedness modulo the central kernel. These criteria
are derived in the Library's parameter spaces by smooth cutoffs in the
matching equations. They leave the construction of the local transfers
and the geometric verification of `CompactOver` separate.
