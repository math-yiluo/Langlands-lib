# Transport of continuous cuspidality to the canonical quotient

The theorem `groupSchemeCanonicalFullAEL2ContinuousCuspidality` proves
`GroupSchemeCanonicalFullAEL2ContinuousCuspidalityStatement`. Let \(f\) be a
continuous function on \(G(\mathbb A_F)\), left invariant under \(G(F)\) and
under the canonical split-centre subgroup `canonicalSubgroup` (the Library's
\(A_G\)). Let \(v\) be a class in \(L^2([G])\) for `canonicalMeasure` that agrees
almost everywhere with \(y \mapsto f(y_{\mathrm{out}})\), where
\(y_{\mathrm{out}}\) is the chosen representative of \(y\). Then \(v\) lies in
`canonicalFullAEL2CuspidalSubmodule` exactly when every mass-one proper
parabolic constant term of \(f\) vanishes at every adelic point, that is,
when \(f\) lies in `normalizedParabolicCuspidalSubrepresentation`.

## Implemented proof

The proof uses the canonical split component of \(G\). Invariance under its positive image and under principal
rational points gives invariance under the positive rational subgroup by
`mem_positiveRationalSubgroup_iff`. The representative therefore descends
continuously by `LeftCosetSpace.lift`.

The inverse of `canonicalL2Equiv` carries the class to the positive
rational quotient. The almost-everywhere equality transports along
`measurePreserving_positiveToCanonicalQuotient`. At a coset represented
by \(g\), invariance gives the same value at \(g\) and at the chosen
representative, so the transported class agrees with the descended
continuous function.

`mem_canonicalFullAEL2CuspidalSubmodule_iff` identifies class membership
under this isometry. `groupSchemeFullAEL2ContinuousCuspidality` identifies
membership there with pointwise cuspidality of the continuous pullback.
That pullback evaluates to the original representative at every adelic
point. The comparison preserves the Haar measures fixed on the two
quotients.

## Classical representatives

`mem_canonicalCuspidalFormL2Image_iff_representative` applies this
criterion to a cuspidal \(L^2\) class with an automorphic representative
invariant under \(A_G\). The representative descends to a continuous
function on \([G]\). Its almost-everywhere agreement with the class
gives square integrability, and the criterion gives pointwise
vanishing of the mass-one proper parabolic periods. This produces an
element of `QuotientCuspidalFormL2Functions` whose class is the given one.
Conversely, a witness for membership in this image gives an adelic
automorphic representative by pullback to \(G(\mathbb A_F)\). The same
representative satisfies the \(A_G\)-invariance and almost-everywhere
equality.

## Sources

The quotient comparison follows Getz–Hahn, *An Introduction to
Automorphic Representations* (2024), (2.19)–(2.22) and Lemma 2.6.2,
printed pp. 68–69 (PDF pp. 85–86). In the proof of (9.40), printed
pp. 265–266 (PDF pp. 277–278), Getz–Hahn obtain pointwise cuspidality
using the smoothing criterion of Lemma 9.2.3, printed p. 243
(PDF p. 255). The Library's positive-quotient criterion obtains the
same conclusion for the supplied continuous representative using
continuity of the period and full support of Haar measure. The source
identifier is `getz-hahn-2024-automorphic-representations`, with SHA-256
`a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.
