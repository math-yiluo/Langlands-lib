# Simultaneous globalization detected by ordinary radial powers

`Langlands.TraceFormula.kpRadialGlobalization` proves `KPRadialGlobalizationStatement`. Let $K$ be a totally complex number field with compact additive adelic quotient. Fix a positive rank $r+1$, a nonzero natural degree $n$ and a Borel Haar measure on the complex general linear group. At finitely many distinct finite places prescribe irreducible square-integrable representations, at least one of them supercuspidal. Choose any further finite place $w$.

There is an ordinary cuspidal index trivial on the split center, with unitary central character and a small spectral presentation with irreducible admissible local components. These components realize the prescribed representations up to individual unramified unitary determinant twists. The component at $w$ is square-integrable. At each other finite place outside the prescribed set the realization has a nonzero integral fixed vector.

For some radii the ordinary matched radial powers are represented by smooth compact kernels at infinity and the infinite operator on this index at the initial kernel has nonzero trace. The assertion leaves the choice of square-integrable representation at $w$ open.

## Proof

As in `KPSimultaneousGlobalization`, choose local tests selecting the desired representations among generic unitarizable irreducibles, with nonzero elliptic orbital integrals near one. Use the supercuspidal selection theorem at one place to give a factor with vanishing constant terms. Apply `kpGlobalRadialTensorTrace` with the extra place $w$ for orbit isolation. Its factor there has regular elliptic support.

Use `kpGlobalTestPresentation` on the resulting tensor. The local components are generic and unitarizable, so nonvanishing of the selected distributions gives all of the required twists. At $w$, if the component were not essentially square-integrable, `padicGenericEllipticCharacterVanishing` would give character value zero on the support of the test. Local vanishing would then imply zero distribution on the test. This contradicts the simultaneous detection. Unitarizability removes the real twist, giving square integrability at $w$.
