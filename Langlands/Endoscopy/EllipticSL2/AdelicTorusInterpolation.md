# Diagonal interpolation for the adelic norm-one tori

For a quadratic extension of a number field with chosen presentation,
`AdelicTorus.principal` sends a regular rational norm-one point to the
adelic point evaluated by `SL2.torusValue`. `exists_test_iff` shows that a
function on these rational points is the restriction of a continuous
compactly supported complex function on the adelic torus exactly when that
restriction has finite support.

`AdelicTorus.Tests` imposes continuity and compact support separately for
each member of `SL2.TorusFunctions`. The criterion `exists_tests_iff`
therefore requires finite support separately for each quadratic extension.
It permits arbitrary dependence on the extension and makes no assertion
about smoothness or relations between local components.

The proof derives the topology of the adelic groups from
`SL2.isConnectedReductive_torus`. The identity
`GaloisPointComparison.rationalCoeffEquiv_left` identifies the section
used in `extendSection` with the principal point used in
`AdelicGroupPoints.rational`. Its restriction to regular points is
injective by `rational_injective` and the two equivalences of coordinates.
The principal subgroup is closed and discrete by `rationalSubgroup_isClosed`
and `rationalSubgroup_discreteTopology`. A compact neighborhood meets it
in finitely many points. Consequently the distinct singleton images,
parametrized by the one-point space with unit point mass, satisfy
`ClosedOrbits`. The criterion follows from `ClosedOrbits.exists_test_iff`
with the whole adelic torus as open set.
