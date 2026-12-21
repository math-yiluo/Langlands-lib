# Both chamber integrals on sections at zero

In AGIKMS, Theorem 6.5.1, Steps 2–3 (pp. 115–116), the integral
comparison concerns the same radical for the two inducing spaces.
`ChamberCoordinates.FlatIntegrals` gives separate tests on this radical
for the maximal and the refined arrows at a parameter $s$. Each test
starts with a section at zero, moves it by the compact chart to $s$,
and takes its inducing value at $w^{-1}u$. The prescribed weak integral
is the value of the corresponding arrow at the identity divided by its
own normalization multiplier. The inducing coordinates for the refined
input and output can be different.

`realizes_iff_flat` proves equivalence with the two operator realizations
when the multipliers are nonzero. Equivariance extends the two source
evaluation formulas at the identity to every group element. The radical
coordinate theorem then gives the tests from the operator realizations.
Conversely, conjugate each arrow by its source and target coordinates
and scale it by the inverse multiplier. Surjectivity of the source
equivalence and the chart puts any section in the required form. The
identity test in the radical coordinate theorem gives the full integral
formula for each conjugated operator. Multiplication by the original
multiplier recovers the given arrow. This argument neither establishes
convergence on a chamber nor compares the two normalized composites.
