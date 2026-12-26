# Regular Lie kernel rows as measured orbital distributions

The application of the character expansion in AGIKMS, Appendix D.4,
pp. 188–189, motivates comparing test functions through Lie algebra
orbital integrals. `KernelRowsStatement` is an internal compatibility
result between the `LieTrace` formulation of Lie transfer and the
`Tempered.OrbitRow` distributions. It does not assert transfer or the
existence of a kernel.

Fix a nonarchimedean local field \(F\), an affine group scheme \(G\)
locally of finite type over \(F\), a unitary additive character, and
a `LieKernel.Kernel` \(P\) for which `LieTrace.Converges P` holds.
For a regular \(x\), `KernelRows.term` uses \(P\)'s measure on
\(G_x(F)\backslash G(F)\). It turns the coefficient \(a\) into
\(a\,d_G(x)\), where \(d_G\) is `lieDiscriminantFactor`, the square
root of the absolute Lie discriminant. Thus the row acts on a
Schwartz–Bruhat function \(f\) by summing terms
\[
 a\,d_G(x)\int_{G_x(F)\backslash G(F)}
       f(\operatorname{Ad}(g^{-1})x)\,d\dot g .
\]

* `KernelRows.rows` preserves the value of any `LieTrace.OrbitalRows`
  whose listed points are regular. It keeps all indices and weights,
  including multiplicities if present.
* If `LieKernel.CoherentMeasures` holds, two regular points with
  identical stabilizers give equal bundled quotient measures, for
  any two coefficients. The bundle records the subgroup, measurable
  space and measure.
* Let \(H\) have the same group scheme hypotheses, \(Q\) be a
  convergent kernel for \(H\) and the same character, \(K/F\) a field
  extension and \(D\) ordinary comparison data. Assume regularity of
  the points of both families of ordinary rows. `LieTrace.OrdinaryMatches`
  on \(f,g\) holds exactly when both rational transversals exist for
  each \(y\) in `D.rows` and the two row distributions agree on the
  respective tests for every choice of the transversals. The source
  coefficients before multiplication by \(d_G\) are `D.Δ y x`, and
  the target coefficients before multiplication by \(d_H\) are one.
  A transversal of an empty image contributes an empty sum. The
  explicit existence clause prevents a missing transversal from
  making a comparison vacuous.

Here the target set is `LieKernel.stable H K y`, defined by conjugacy
after extension to \(K\). The comparison uses exactly this set for the
specified \(K\).
