# Haar pushforward of compactly supported tests

For an open surjective homomorphism of locally compact, second-countable
Hausdorff abelian groups, integration over the kernel fibres sends compactly
supported continuous complex tests to compactly supported continuous tests.
With the specified Haar measures, the resulting map is surjective and
intertwines integration against every continuous complex weight with
integration against its pullback.

The proof uses the Weil integration formula in `QuotientMeasureExistence`.
The homomorphism identifies the space of left cosets of the kernel with the
target group. Translation invariance and regularity make the transported
quotient measure Haar there. Haar uniqueness supplies the scalar relating it
to the specified target Haar measure. Complex fibre averaging uses
`complexifyCompactMap_eq_quotientAverage`. To lift a target test, pull it back
and multiply it by a compact bump whose fibre integral is one on the support
of the target test, then divide by the Haar scalar. A pulled-back weight is
constant on each fibre, so it factors out of the fibre integral.
