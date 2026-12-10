# Shrinking last-row sphere boxes

Apply the last-row map of \(U(m+1)\) to the exponential of the horizontal
Lie algebra directions. The row stays in the positive hemisphere near
the identity. In the ratio chart its derivative at zero is the identity,
so the inverse function theorem gives an open partial homeomorphism on a
neighborhood of zero. Sufficiently small coordinate boxes therefore have
injective last-row maps and measurable sphere images.

The ratio chart expresses sphere measure as a Lebesgue integral. Change
variables by the local ratio map to write the normalized sphere measure
of each small box image as a box average. The integrand is the ratio-chart
density times the absolute determinant of the ratio map derivative.
Both factors are continuous on a neighborhood of zero and equal one
there. The average tends to one by `tendsto_average_ball_zero_fin`.
This is the horizontal factor in the last-row integration calculation.
