# Weights away from a place of cancellation

`VanishesOnArchSlice x v a` requires that the integral over the local
orbit at `v` vanish with all other matrix coordinates held fixed. This
allows a weight at any other infinite place to remain in the product
integral. The lemma `integral_other` uses `integral_eq_of_update` from
`KPArchJointFubini` to integrate at `v` first and pull out that weight.
For the nonintegrable case the statement uses the zero convention for the
Bochner integral. It does not assert integrability of arbitrary weights.

`VanishesOnArchSlice.splitSource` passes cancellation at every scalar
translate of a joint spherical test to the split average, given matching
operators satisfying `MatchesSplitScalar` and a regular semisimple matrix.
Fix the other matrix coordinates. The one-place orbit map into the whole
tuple is proper by the closed embedding that inserts a coordinate. Its
image lies on the conjugacy class obtained by inserting the given matrix
at `v`. Hence `compact_restriction` and `integral_compact_average` apply
on this slice, justifying exchange of the two integrals.

`signed_vanishes_slice` applies this argument to the signed mass condition
and `signed_equalModulus_orbit`. It applies to every regular semisimple
matrix split with equal eigenvalue moduli at the distinguished place.
