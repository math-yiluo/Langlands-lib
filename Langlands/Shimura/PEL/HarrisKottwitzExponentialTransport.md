# Exponential transport for the Harris norm-one chart

The map `harrisReindexedUnitaryLieProjection` takes the complex Lie chart,
removes the split scalar direction, and reindexes the matrix factors by the
chosen equivalence of real places. On a real tangent vector its matrices are
the norm-one tangent matrices, and the image lies in the unitary real form.

When every norm-one element has positive multiplier,
`harrisReindexedNormOneChart_pointsExp` identifies the image of the projected
similitude exponential with the unitary exponential curve. The proof uses
the algebra equivalence of the real matrix chart, followed by preservation
of the exponential under evaluation at each matrix factor.

The derivative lemma `hasDerivAt_transportNormOneAction_pointsExp` combines
the orbit derivative in the unitary factor with the derivative of the positive
scalar character. The multiplier coordinate of the original tangent vector
enters with a factor of one half from the positive square root in the
norm-one decomposition.
