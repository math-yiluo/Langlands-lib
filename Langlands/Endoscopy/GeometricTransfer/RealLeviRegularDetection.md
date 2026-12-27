# Detection on a real twisted Levi

`GeometricTransfer.RealLeviRegularDetectionStatement` states a
separation property for unweighted orbital integrals. It is an
internal real analogue of the separation problem in
`SimultaneousTransfer.LeviSeparation`, formulated for the real
component quotient of `GeometricTransfer.KOrbital`. This file states
the property and does not prove it.

Let \(L\) be a real twisted Levi with rational origin \(z\), as in
`MW.LeviSpace`. Its underlying parabolic pair includes the
connected reductivity of the ambient group \(G\). Write \(m:M\to G\)
for the Levi inclusion, \(\alpha\) for the ambient twist and
\(\beta\) for the Levi twist at the origin. Assume that both twists
have finite geometric outer order.

Choose any `KOrbital.Component` for \(\beta\) with finite-dimensional
real model space. This includes the source character, measures,
neutral centralizer data and convergence on smooth compactly
supported tests. Let \(f\) belong to the corresponding invariant
quotient. At each strongly regular Levi point \(p\) use the
component's own normalized functional `c.orbital.tests.eval p`.
The assertion is that \(f=0\) if all these functionals vanish on \(f\)
for those \(p\) for which \(m(p)z\) is also strongly regular in
the ambient twisted space. Both strong regularity conditions use
`SimultaneousTransfer.RegularModel`.

This isolates global detection of a class on the Levi from local
cutoff and weighted comparison arguments. There is no continuity
assumption on a family of independently chosen centralizer measures
as the orbit varies.
