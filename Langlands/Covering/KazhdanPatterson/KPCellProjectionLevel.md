# Fixed levels for simultaneous cell projections

Let $I$ be the Levi congruence subgroup for the partition into singletons,
and let $\widetilde I$ be its lift using the specified local splitting.
`KPCellProjectionAtLevel` asks for interpolated tests satisfying the
ordinary and genuine trace prescriptions of `IsKPFiniteCellProjection`
on two sets of competitors. Only the subsets with nonzero $I$-fixed
space downstairs or nonzero $\widetilde I$-fixed space upstairs need to
be finite. The ordinary fixed vectors are computed after transporting the
representation to the test group. The tuple and uniformizer are fixed
before the two sets are chosen.

`kpInterpolatedCellTest_mem` and `kpInterpolatedCoverTest_mem` prove
bi-invariance at these levels for all choices of interpolation coefficients.
Each summand downstairs is a scalar multiple of a double coset indicator.
Upstairs the character projection also takes a finite sum of translates by
kernel elements. Centrality lets those translates commute with left
translation by the level, and associativity handles right translation.

`kpCellProjectionAtLevel_of_finite` deduces the assertion from simultaneous
projection on all finite competitor sets. First choose coefficients for
the two finite subsets with nonzero fixed spaces. For a competitor outside
these subsets, `Character.distribution_eq_fixedVectors` computes the trace
on the zero space. Apply the finite-set hypothesis once more with this
single competitor on its side and the empty set on the other side. Its
prescribed trace therefore equals zero too. This gives all the required
equalities for the original coefficients, keeping the orbital matching
and anti-genuineness from the first choice. The argument does not prove
finiteness for any particular global family.
