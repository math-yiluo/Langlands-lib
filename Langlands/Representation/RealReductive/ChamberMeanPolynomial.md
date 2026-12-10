# Polynomial growth from a chamber mean inequality

The theorem `exists_polynomial_bound_of_mean` gives a polynomial bound for a
positive continuous function on a Euclidean space which is monotone in the
directions of a closed polyhedral chamber. It assumes that the symmetric mean
over bounded increments exceeds the function by at most an exponentially
small relative error in the depth inside the chamber. The weighted increment
law has positive mass near an interior increment.

The proof sets an axial coordinate equal to one at that increment and scales
the transverse coordinate so that positivity of the quadratic barrier
forces every chamber form to be bounded below by a positive multiple of
the axial coordinate. The strict relative gain from `exists_barrier_submean`
then exceeds the error in the mean inequality beyond a fixed cutoff.

For each point \(H\), the proof maximizes the ratio of the barrier to the
function on the closed cone truncated at height \(T+P\). The height \(T\)
is linear in \(\|H\|\), and \(P\) bounds all axial increments. A maximizing
point below height \(T\) would give a contradictory comparison between the
two means. A maximizing point at height at least \(T\) lies above \(H\)
in every chamber form, so monotonicity bounds the function at \(H\) by its
value there. Comparing the maximum with the ratio at a fixed point on the
axis gives the polynomial bound.
