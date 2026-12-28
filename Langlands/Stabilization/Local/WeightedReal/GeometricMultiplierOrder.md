# A uniform order for supports with compact orbit representatives

The source of `GeometricMultiplierOrderStatement` is the recovery of
summands by affine characters in Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1 (2016), V.2.1, printed p. 497,
proof of (6), using (8) on p. 496. It isolates the generalized
eigenvector property needed to separate distributions with distinct
character values. It is a derived analytic statement.

Use the real orbital quotient \(A\) of `RealGeometric`, with the
`SourceData` measures and character, and the convergence assertion
`Transfer.Archimedean.OrbitalStatement` of archimedean endoscopy.
Support on \(S\) means vanishing on every test whose topological
support misses \(S\), following the convention in `ArchOrbital.supported`
for I.5.2, pp. 120–122. Suppose a compact subset of the real chart
meets every twisted orbit through a point of \(\overline S\). For
example, this holds if \(S\) is a closed finite union of twisted orbits,
by taking a representative in each orbit. The closure condition matters
when a single orbit fails to be closed.

Let \(m\) be a smooth complex function constant on twisted orbits
and zero on \(S\). For each continuous linear form \(\delta\) on \(A\)
supported on \(S\), there is an \(n\ge 0\) such that
\[
  \delta\bigl(A.\mathrm{proj}(m^k f)\bigr)=0
  \quad(k\ge n,\ f\in C_c^\infty(\widetilde G(\mathbb R))).
\]
The exponent may depend on \(\delta\) and \(m\) and works for all
compact test supports. In the character application \(m=\widetilde\chi-a\)
where \(\widetilde\chi\) is invariant and takes the value \(a\) on \(S\).
Multiplication on tests uses the indicated function with no complex
conjugation or change of Haar measure. This gives the power relation
for one weight. Separation of several weights also needs characters
distinguishing them.
