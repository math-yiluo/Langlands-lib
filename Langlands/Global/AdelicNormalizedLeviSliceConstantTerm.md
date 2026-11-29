# Intrinsic constant terms of normalized Levi slices

Let \(Q\subseteq P\) be standard parabolics with \(P=MU\).
`NormalizedLeviSliceConstantTermStatement` concerns a continuous function
\(\phi\) on \(U(\mathbb A)M(F)\backslash G(\mathbb A)\). Fix an adelic point
\(k\) of \(G\). The constant term of the slice
\(m\mapsto\delta_P(m)^{-1/2}\phi(mk)\) along the intrinsic parabolic
\(Q\cap M\) is
\[
  m\longmapsto \delta_P(m)^{-1/2}\,(\phi_Q)(mk).
\]
Both constant terms use the normalized radical quotient measures.

The intrinsic family's root data identify its unipotent radical with
the represented intersection of the ambient \(Q\)-radical and \(M\).
`subgroupConstantTerm_leviFibre` then identifies the unnormalized
integrals by the measure-preserving projection between the two radical
quotients. The half-modulus character is trivial on the points of the
intrinsic radical because their character logarithm is zero. Its inverse
therefore factors out of the integral at the fixed Levi argument \(m\).

At a Levi argument \(b m\) with \(b\) in the norm-one subgroup of \(M\),
`constantTerm_normalizedLeviSlice_mul_of_mem_normOne` expresses the
normalizing factor at \(m\). The character logarithm of the image of
\(b\) in \(P(\mathbb A)\) is zero by functoriality.

## Provenance

This identity combines the restriction to a smaller Levi quotient in
Mœglin–Waldspurger, *Spectral Decomposition and Eisenstein Series*,
I.3.4, p. 45, with the half-modulus normalization of the inducing
space in Lapid, *On Arthur's asymptotic inner product formula of
truncated Eisenstein series*, §2, printed p. 311.
