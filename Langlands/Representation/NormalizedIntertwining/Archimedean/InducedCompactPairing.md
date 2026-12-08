# The compact integral pairing of induced modules

`inducedCompactPairing` integrates the pairing of the Levi slices of two compact-finite induced functions over the maximal compact subgroup. `integrable_slice_pairing` supplies integrability. This follows by expanding the slices in the finite-dimensional translates of each function, so the pairing of the slices is a continuous scalar function on the compact group. The resulting integral is conjugate-linear in its first argument and linear in its second.

The slice of a right-translated induced function at a compact point is the original slice at the right-translated point. Thus `inducedCompactPairing_compact` follows from right invariance of the measure on the maximal compact. This part of the compact-picture construction applies to arbitrary sesquilinear pairings of Levi functions and arbitrary inducing parameters.
