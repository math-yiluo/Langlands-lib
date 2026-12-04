# Relative cohomology after removing the positive scalar

Assume the matrix size \(n\) is positive. The norm-one compact group
and Lie algebra include into the Harris similitude stabilizer and Lie
algebra. The projections of `HarrisUnitaryCentralSplitting` remove the positive real scalar from the
stabilizer and subtract the infinitesimal scalar part from the Lie
algebra. Inclusion and projection preserve the stabilizer Lie
subalgebras and the adjoint actions. In particular, conjugation by a
stabilizer element has the same matrix action as conjugation by its
norm-one projection, since the scalar matrix commutes with every matrix.

`harrisUnitaryRelativeCohomologyEquiv` uses these maps on the relative
cochains of `harrisPair` and `harrisUnitaryStabilizerPair`. It assumes
\(0<n\), and that the positive real scalars and their infinitesimal
generator act trivially on the coefficients. The group projection
divides by the positive square root of the multiplier, which is
positive on the stabilizer when \(0<n\). This gives the factorization of
a stabilizer element as a norm-one element times a positive scalar. The group and Lie actions then agree under
the projections. On the bigger Lie algebra the composite of the two maps
changes a cochain argument by a multiple of the scalar generator, which
lies in the stabilizer Lie algebra. Under these hypotheses,
`cohomologyEquivOfSplitProjection` gives, in every degree, the linear
equivalence of relative cohomology groups induced by restriction along
the inclusion.
