# Stable classes and regular support on the source

These definitions specify the distribution spaces and measure factors used
in Mœglin–Waldspurger II.1.10, II.1.16 and III.7.4(1). The source is the
non-archimedean `SourceSpace` with its normalized orbital integrals.

`StableSource` records the quasi-split inner case with trivial character,
coherent orbital measures and finite transversals of rational classes in
regular geometric classes. The compatibility of torus measures uses the
geometric transport condition of `Stable.TorusMeasures` on the source
itself. With these coordinates the stable sum has unit coefficients,
recorded by `sourceRows`. Its joint kernel defines the stable quotient,
and `stableSourceGeom` intersects the annihilator of this kernel with
`sourceGeom`. The representatives and measure compatibility are input data.

For a `SourceLevi` the points of `L.L.regular` are strongly regular in both
the Levi and the ambient space. Membership in `regularGeom` requires a
finite set of these points such that the distribution annihilates every
compact test vanishing on the union of their rational Levi orbits. The
finite witness matters because the entire regular set can be dense.

`measuredValue` evaluates a weighted integral using the distribution
coordinate for the dual Levi Haar line and the test coordinate for the
ambient Haar line. It restricts the first argument to the specified
submodule before forming its tensor product. `MeasuredAgreement` tests
equality for every such measured input and every measured orbital class.
`MeasuredStability` requires vanishing whenever the test coordinate maps
to zero in the stable quotient.
