# Geometric distributions in a real twisted chart

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), V.1.3, p. 474, recalls the definition of
\(D_{\mathrm{géom}}\) from I.5.2. It also uses a test cutoff equal to
one in a neighborhood of the heights of the supporting classes to extend
weighted orbital integrals. `RealGeometricExtensionStatement` gives the
corresponding extension on the invariant quotient for every geometric
distribution. This is the unweighted case, which uses only the support
condition on the distribution. No weighted integral is defined here.

## Orbital quotient and support

Work in a twisted chart with real points \(X=G(\mathbb R)\) and automorphism
\(\alpha\). `realOrbit` takes \(y\) to
\(\{x^{-1}y\alpha(x):x\in X\}\), using `rationalTwist`. `realArchOrbital`
specializes `Endoscopy.GeometricTransfer.ArchOrbital` to complex compact
smooth tests on \(X\), with evaluation given by the underlying function.
Its topology is the locally convex chart topology `testTopology`.
The lemma `testTopology_complex` checks joint continuity of complex scalar
multiplication using postcomposition by \(i\) in charts and the real and
imaginary parts of the scalar.

Use `realSourceForm` for every regular orbital evaluation. The input
`Transfer.Archimedean.OrbitalStatement` from the Endoscopy programme gives
the absolute convergence needed to construct those linear forms. These
are the raw `sourceOrbital` integrals with the quotient measures of
`SourceData`, using the full stabilizer and the factor \(\omega(x)\).
The value is zero for nontrivial restriction of \(\omega\) to the
stabilizer. We use `measureFrame` with the chosen Haar measure in
coordinate one. The quotient \(I\) is by the common kernel, so multiplying
each evaluation by a nonzero normalization constant leaves \(I\) unchanged.

`realGeom` is the submodule of the continuous dual of \(I\) consisting
of functionals whose pullbacks to tests are supported on a finite union
of real orbits. Here support on \(S\) means vanishing on every test whose
closed support is disjoint from \(S\).

## Extension

The height in the chosen coordinates is
\(H_j(x)=a_j+\log|\chi_j(x)|\) for \(\alpha\)-invariant rational characters.
Assume \(H\) smooth, as in `RealHeightProjectionStatement`. With \(I_{ac}\)
the quotient `realIac` of V.1.2, there is a unique complex linear map
from `realGeom` to the continuous dual of \(I_{ac}\) extending the given
pairings on compact tests and satisfying
\[
  T(\delta)([f]_{ac})=\delta\bigl([f\,(b\circ H)]\bigr).
\]
This holds for any supporting set \(S\) of \(\delta\) and any compact
smooth \(b\) equal to one near each point of \(H(S)\). In particular,
on a finite union of orbits the height has finite image. Requiring a
neighborhood allows distributions that differentiate the test function.
