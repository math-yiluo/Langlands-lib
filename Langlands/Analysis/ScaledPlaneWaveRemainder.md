# The remainder after the leading plane-wave term

The recurrence for `scaledPlaneWaveJet` splits a jet into its
value at zero scale and the scale times a remainder. The recurrence
for `scaledPlaneWaveJetRemainder` collects the directional derivative
of the tail jet and the covector multiplier times the tail remainder.
This formula defines the remainder at every scale.

`CoordinateScalarOperator.scaledPlaneWaveRemainder` collects the jet
remainders for the top order and the full jets for the lower orders,
with one factor of the scale removed from each lower-order term.
Thus the scaled amplitude action is the principal-symbol
multiplier, including \(i^r\), plus the scale times this remainder.

The remainder preserves the topological support bound of the
amplitude. The jet recurrences vanish off that support because the
input and the successive derivatives vanish in a neighborhood there.
For globally smooth coefficients and jointly smooth families of
covectors, scales, and amplitudes in normed real parameter spaces,
the remainder is also jointly smooth. The derivative in the spatial
variable is the derivative of the full family applied to a vector
with zero parameter component.
