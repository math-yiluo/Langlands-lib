# Weighted values of tests with a central character

Arthur, *A stable trace formula III. Proof of the main theorems*, §3,
pp. 28–29 and 38–39, uses weighted evaluations on central character
tests, including arguments with singular semisimple part. This module
implements the height convention for extending a compact weighted row
`I` to such tests. It works on a subspace `A` of tests of compact support
modulo the centre. The local additive group instance on this subspace
comes from its complex module structure.

`projectedTest` takes the compact slice at the ambient height
`leviHeight L.L y` for a Levi height `y`. `projectedRow` evaluates `I`
on that slice. `projected` combines these rows by `SourceHeight.byHeight`.
On geometric distributions `projected_apply` gives the sum over `y` of
the values of `I` on the height `y` part of the distribution and the
corresponding projected slice. The proof passes evaluation on a fixed test
through the sum using `finite_rows`. Values outside geometric arguments
use a linear extension and have no asserted intrinsic meaning.

On a single occupied fibre the sum reduces to just one term
(`projected_fibre`). On regular rows `projected_regular` uses
`inputAt_eq` to express this as evaluation on the slice at the ambient
image of the point. Consequently covariance on compact inputs gives the
inverse character law by `Inclusion.regular_data`. `projected_germs`
transfers the germ property for each projected compact input by local
constancy of the Levi height.

Finally `zero_slice` and `uns_slice` give the compact test restrictions on
each slice by the defining intersections. In particular the projected
inputs of an unstable test in the parabolic null space annihilate the
stable rows at every height, also at the ambient image of a Levi point.
