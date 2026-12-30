# Geometric inputs for extension of bundle presentations

`Langlands.Ngo.Hitchin.ExtensionPresentationReductionStatement` is a
sufficient criterion for `ExtensionPresentationStatement`. It takes three
independent geometric assertions in the same universe.

* `BunSchemeDiagonalStatement` represents the isomorphisms between two
  bundles on a proper smooth curve in families by a scheme locally of
  finite presentation over the parameter scheme.
* `BunSpreadingStatement` descends a family of bundles over an affine
  parameter scheme to locally finite type parameters.
* `BunReductionLiftingStatement` lifts an existing reduction of a bundle
  across an affine square-zero extension of the parameters, including its
  specified comparison with the restriction of the bundle.

These assertions concern arbitrary smooth affine groups. The conclusion
keeps the commutative groups, geometric lifting hypothesis and given
source presentation of `ExtensionPresentationStatement`.

The criterion comes from applying the three assertions to the point
fibres of a chart. Spreading gives local finite type of the chart via
its point fibres over locally finite type tests. The diagonal represents
the new fibres locally of finite presentation. Reduction lifting, followed
by lifting in the given presentation, gives their infinitesimal lifting
property. Surjectivity uses the separate hypothesis over algebraically
closed fields. This module states the implication.
