# Classical cuspidal density on the canonical adelic quotient

`groupSchemeCanonicalClassicalCuspidalDensity` proves
`GroupSchemeCanonicalClassicalCuspidalDensityStatement`. The two submodules
lie in \(L^2(A_G G(F)\backslash G(\mathbb A_F))\) for `canonicalMeasure`.

The proof uses `canonicalL2Equiv` to identify both submodules with their
counterparts on the positive-torus quotient. The classical transport is
`mem_quotientCuspidalFormL2Image_iff` and the full cuspidal transport is
`mem_canonicalFullAEL2CuspidalSubmodule_iff`.

For the inclusion of the closure in the full cuspidal submodule, take a class
in the classical image. On the positive quotient it is the class of a
classical representative. `positiveCuspidalFormL2ToContinuousParabolic`
forgets the automorphic finiteness and growth conditions and keeps a
continuous square-integrable representative with zero normalized parabolic
periods. `positiveParabolicCuspidalL2ToLp_mem_fullAE` puts its class in the
full cuspidal submodule. The classical image therefore lies in the canonical
full submodule, and `isClosed_canonicalFullAEL2CuspidalSubmodule` gives the
inclusion of the closure.

For the reverse inclusion, `groupSchemeClassicalCuspidalHilbertDensity`
approximates the transported class in norm. The center-conjugation hypothesis
is supplied by `adelicEnvelopingCenterConjugation`, and maximal compactness
supplies compactness of the subgroup at infinity. The approximant has a
continuous quotient representative whose adelic pullback is automorphic.
`rationalAutomorphicFunctionComparison` realizes that pullback as an
automorphic form of the Library's classical carrier. The positive-quotient
criterion `groupSchemeFullAEL2ContinuousCuspidality` gives pointwise
vanishing of the mass-one periods of that pullback, and
`mem_adelicCuspidalSubrepresentation` makes it a cusp form. The
almost-everywhere equality with an \(L^2\) class supplies square
integrability. These witnesses put the approximant in the classical image.
Transport back along the isometry preserves the metric bound.

This proves the norm-density assertion of Getz–Hahn, *An Introduction to
Automorphic Representations* (2024), Theorem 9.7.3, printed pp. 265–266
(PDF pp. 277–278), for the Library's square-integrable classical carrier.
The positive-quotient approximation uses the compact spectral argument of
§9.3, printed pp. 246–247 (PDF pp. 258–259). The carrier uses the
slice-wise smoothness and common finite level of Borel–Jacquet,
*Automorphic Forms and Automorphic Representations* (1979), §§4.1–4.3,
printed pp. 194–195 (PDF pp. 189–190). The tensor convention in Getz–Hahn
(6.1), printed p. 158 (PDF p. 172), additionally asks for one
finite-dimensional space containing all archimedean slices.

Registered sources

- `getz-hahn-2024-automorphic-representations`,
  SHA-256 `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.
- `borel-jacquet-1979-automorphic`,
  SHA-256 `3b9fe0145da81d870ef8967be83635cd440a2581fe043e64e63324e22dec4db5`.
