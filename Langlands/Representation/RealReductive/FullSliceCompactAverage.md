# Compact averaging of full slice tests

`fullSliceLeftAverage` transports the integral of the left translates of a
smooth compactly supported function to a full slice test. The averaging map
is complex linear in the weight on the maximal compact subgroup with a
finite measure. For a left-invariant measure, translating the weight
translates the averaged test.

`chartEnvelopingHom_surjective` lifts each enveloping algebra generator
through the complexification of the exponential chart Lie equivalence.
Induction lifts products, sums and scalars. A central element therefore
has central image, so `fullSliceEnvelopingTest_leftAverage` applies
commutation of central differentiation with compact left averaging for
an inner complex adjoint action.

`integratedOperator_fullSliceLeftAverage` pushes forward slice Haar
measure along `fullSliceEquiv`. The integral formula for manifold tests
then identifies integration of an averaged test with composition by the
compact weighted orbit operator.
