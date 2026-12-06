# Cancellation in the normalized adjacent intertwining family

`RationalFamily.HasBoundedSliceTestsOn P D` expresses the scalar bound
with denominators cleared. For each input vector in the source induced
space at parameter zero and each algebraic complex linear functional on
the corresponding target space, the absolute value of the test on the
fixed-space numerator is bounded by a constant times the absolute value
of the denominator on \(D\). The constant can depend on the input vector
and functional.

`RationalFamily.isAdjacentSliceNormalization_of_cancel` uses the
one-variable form of the normalization relation. Restrict the
unnormalized family to the active line. Transport of sections puts its
numerator and the normalized numerator between the same two induced
spaces at parameter zero. Evaluation of the slice normalizing scalars
and surjectivity of the slice character parametrization then identify the
cleared relation with an equality of polynomial families on characters.
After division of both the normalized numerator and denominator, the
relation holds after multiplication by their common factor. The original
denominator has a nonzero value, so the common factor is nonzero on a
dense subset of the slice. Polynomial equality on this locus proves the
cleared relation everywhere.

`RationalFamily.exists_adjacentRegularPresentation_of_sliceBounds` applies
the slice cancellation when \(D\) is dense in the unit circle, carries
the cleared relation through division, and pulls the result back to the
full parameter space. The denominator of the pullback is evaluated on
the difference of the exchanged block parameters. It is nonzero whenever
those parameters have equal real parts.
