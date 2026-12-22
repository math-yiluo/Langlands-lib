# Regular orbital integrals in the real equisingular space

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), V.1.3, pp. 474–475, uses the condition
\(M_\gamma=G_\gamma\) on a semisimple class. V.1.11, p. 489, singles out
orbital distributions supported on \(\tilde G\)-regular elements in the
reduction of V.1.10. `RealRegularStatement` gives an inclusion needed for
this comparison on one real component. The reduction itself also involves
local representatives of weighted integrals, which do not occur here.

## Indices and normalization

`realAmbientRegular L` takes strongly regular indices \(p\) of the Levi
for which the image \(m(p)z\) in the ambient chart is strongly regular.
Here \(m\) is the Levi inclusion and \(z\) is the origin chosen in
`MW.LeviSpace`. Both conditions use `SimultaneousTransfer.RegularModel`,
which requires a commutative full centralizer with torus identity component.
The algebraic assertion assumes finite geometric outer order of the Levi
automorphism \(\beta\), as in `Transfer.Archimedean.SourceData.finiteOrder`.
It gives equisingularity at **every** member of the rational twisted orbit.

For a set \(S\) of regular indices, `realRegularSpan` is the span in the
continuous dual of \(I\) of the evaluations at those indices. We use the
measure frame of `realArchOrbital` and the unweighted `realSourceForm`

\[
 f\longmapsto\int_{Z_p(\mathbb R)\backslash M(\mathbb R)}
     \omega(x) f(x^{-1}p\beta(x))\,d\nu_p(x).
\]

Here \(Z_p\) denotes the full stabilizer and \(\nu_p\) the quotient measure
of `SourceData`. The value is zero if \(\omega\) is nontrivial on the
stabilizer. No discriminant is inserted. Rescaling individual evaluations
by nonzero factors preserves the span by linearity.

## Assertions and inputs

The Endoscopy convergence statement `Transfer.Archimedean.OrbitalStatement`
provides linear forms on compact tests. With `RealInvariantQuotientStatement`
and the Trace Formula estimate `OrbitalDensityStatement` for each orbit,
each evaluation gives a unique continuous functional on the quotient.
Every such functional is supported on its rational orbit and belongs to
`realGeomAt` for the corresponding semisimple class. Thus the span for
arbitrary \(S\) lies in `realGeom`, and the span for `realAmbientRegular L`
lies in `realEquisingularGeom`. These inclusions use only the support and
centralizer assertions once the functionals are continuous.
