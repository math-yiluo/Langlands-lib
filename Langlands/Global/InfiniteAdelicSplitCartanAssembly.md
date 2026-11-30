# Split Cartan subalgebras from the complexified places

`infiniteAdelicSplitCartan_of_placeRanges` reduces the split Cartan statement
at the archimedean adeles to the corresponding property for the differential
of each maximal torus at every complexified infinite place.

A maximal torus in the rational Levi is maximal in the parabolic by the
Levi product decomposition and `IsMaximalTorus.comp_of_radical_complement`.
It is then maximal in the ambient connected reductive group by
`IsMaximalTorus.comp_parabolic`. Its complexified archimedean differential
has a Lie subalgebra as its range, with underlying subspace the complex
span of the curve tangents of the torus image.

By `complexifiedTangentCoordinates_lie`, the archimedean coordinate
equivalence preserves the bracket at each place and therefore gives a Lie
equivalence to the finite product of the complex-place Lie algebras.
`map_range_complexifiedTangentCoordinates` sends the torus differential's
range to the product of the placewise ranges. The product is split Cartan
by `IsSplitCartan.pi` under the placewise hypotheses. `IsSplitCartan.map`
transports it back along the inverse Lie equivalence.
`exists_archimedeanParabolicElement` supplies the element of the torus span
and its spectral properties.
