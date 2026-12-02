# Compact support and derived residue reduction

Let \(k\) be a field of positive characteristic different from \(\ell\), let
\(s=\operatorname{Spec} k\), and let \(a:X\to s\) be separated of finite
type. Let \(\mathcal O_E\) and \(\kappa_E\) be the integers and residue
field of a finite intermediate extension \(E/\mathbb Q_\ell\) in
\(\overline{\mathbb Q}_\ell\). Suppose \(T\) is a bounded constructible
complex of condensed \(\mathcal O_E\)-modules on the pro-étale site of
\(X\). The hypothesis in `IntegralCompactResidueComparisonStatement`
identifies the derived residue reduction of \(T\) with \(\nu_X^* B\), for
a given bounded below complex \(B\) of étale \(\kappa_E\)-sheaves.

The conclusion is an isomorphism in \(D(\kappa_E)\) between the derived
pro-étale sections of the derived residue reduction of \(Ra_! T\) and
\(\mathrm{R}\Gamma_c(X_{\mathrm{\acute et}},B)\). The integral lower
shriek uses the bounded constructible functor
`PadicIntegersRingObj.boundedConstructibleLowerShriek`. The étale compact
support uses `Etale.compactlySupportedGlobalSections`.

The proof `nonempty_integralCompactResidueComparison` writes the integral
lower shriek in the ambient derived category as \(Rp_*j_!\) for its
defining compactification \(a=pj\). Extension by zero is exact, so
\(j_! T\) is bounded below. The residue pushforward comparison for
bounded below complexes exchanges reduction with \(Rp_*\), and
`residueFieldDerivedPushHom` puts the result in pro-étale sheaves of
\(\kappa_E\)-modules. The general derived extension-of-scalars isomorphism
`derivedOpenImmersionShriekIso` exchanges reduction with \(j_!\).
The finite coefficient equivalence transports this last comparison from
module objects to sheaves of \(\kappa_E\)-modules.

The supplied isomorphism with \(\nu_X^* B\) now allows the proof to use the
étale and pro-étale compact-support comparison for that compactification.
The comparison for derived global sections and the invertible comparison
unit on the bounded below étale \(Rp_*j_!B\) give the derived étale
sections. Independence of the compactification on bounded below étale
complexes identifies the result with the compactification chosen in
`Etale.compactlySupportedGlobalSections`. This composition of comparisons
for \(j_!\), \(Rp_*\) and derived sections is the origin of the statement.
