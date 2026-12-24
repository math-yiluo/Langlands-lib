# Intertwining families for exchanged constituents

Consider the component comparison for the normalized operators in AGIKMS,
§1.7 and Appendix A.6. Suppose the reflection of the enlarged Levi takes
the special constituent \(V\) onto \(V^\perp\). Choose its split exponent
\(\xi\). For a reflection-invariant twist \(\nu\), write \(J\) for
`Realized.exchange` on the source and \(J'_b\) for the corresponding
equivalence at the pulled-back target coefficient, with sign \(b\).
These maps take a full section to its projection onto \(V\) on both
components. Thus each projected model has two unrestricted charts.

`WeylReflection.exchangeProjection` sends an arbitrary full intertwiner
\(N\) to \(J'_b N J^{-1}\), identifying the target with any equal
two-chart space with its translation action. Equivariance follows by
moving the group action through \(J^{-1}\), \(N\) and \(J'_b\) in turn.
`project_viaExchange` and `viaExchange_projection` prove the two inverse
identities with `viaExchange`, using the underlying function of the
projected target section and cancellation of the source equivalence.

`projectEven` and `projectOdd` use the target spaces for the representatives
\(i(w)\) and \(i(w)\epsilon\). For `exchangeLift` projection recovers the
ordinary diagonal lift exactly. For `exchangeLiftOuter` it recovers the
lift that switches charts and pulls back by the source reflection.

Let \(p(z)\) be a complex one-parameter family of invariant twists. For the
positive sign the special operator acts at \(p(z)+\xi\). For the negative
sign both this parameter and the special coefficient are first pulled back
by the reflection. In either case suppose the unnormalized special family
has meromorphic scalar tests on a specified set, the normalized family has
scalar tests continuous at zero, and the former is a specified scalar
multiple of the latter in a punctured neighborhood of zero. The theorems
`regularity_exchangeLift` and `regularity_exchangeLiftOuter` give
`ChartRegularity` for the projected full families. They rewrite the
projection at each twist and apply the two ordinary chart comparisons.
This keeps the same scalar factor, including when the chosen path is
centered at an imaginary twist. The tests use compact-finite input and
continuous scalar functionals on the Hilbert model of each output chart.
