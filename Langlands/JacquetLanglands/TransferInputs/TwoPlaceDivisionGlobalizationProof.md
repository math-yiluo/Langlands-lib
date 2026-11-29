# Proof of the two-place globalization of a local division algebra

`twoPlaceDivisionGlobalization` proves
`TwoPlaceDivisionGlobalizationStatement`.

The completion model gives a totally complex number field \(K\), three
distinct finite places \(v,w,r\), and a topological field isomorphism
\(K_v\simeq F\). A finite basis over \(F\) shows that \(D\) has a small
carrier. Transport the scalars on this small model of \(D\) through
\(K_v\simeq F\). The result is again a central division algebra and has
dimension \(n^2\) over \(K_v\).

Its local Brauer invariant has exact order \(n\).
`exists_twoPlaceDivisionAlgebra` prescribes this invariant at \(v\) and
its negative at \(w\). This supplies the global division algebra, the
division properties at \(v,w\), and all finite split charts. The
archimedean charts assemble to the chart over the infinite adele ring
by `nonempty_infiniteAdeleMatrixChart`.

Injectivity of the invariant map gives equality of the Brauer classes
of the completed algebra at \(v\) and the small model of \(D\).
`nonempty_algEquiv_of_divisionClass_eq` identifies the two as algebras
over \(K_v\). Composing with the small model's equivalence to \(D\)
gives the scalar-compatible ring isomorphism. It and its inverse are
semilinear over continuous maps of the base fields, so both are
continuous for the module topologies.
