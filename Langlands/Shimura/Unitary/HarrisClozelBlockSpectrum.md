# Trace moments grouped by rational primes

For a fixed `TraceSpectrum`, `extendCorners` leaves the tests on the exceptional set in place and supplies test functions from local Hecke corners elsewhere. `hasSum_extend` computes the trace after adding any finite set of these places. It assumes integrability, a fixed-space dimension bound of one away from the exceptional set, and the trace class condition for the extended operator.

Suppose the exceptional set is the preimage of a set of rational primes. For each remaining prime let a monoid map to each of the corners above it. `blockCharacter` evaluates the product of the local characters on these images. Its norm at a fixed input is bounded uniformly in the summand. Inputs whose images are related by star give complex conjugate values.

`blockCorners` assembles these images into a family of corner tests. `hasSum_blocks` computes the trace after adjoining any finite set of rational prime blocks. The summand is the original weight times the product of the block characters on this set.

## Origin

`hasSum_extend` specializes `TraceSpectrum.hasSum` using the two evaluation rules for `extendCorners`. The bounds and conjugation identities follow by multiplying `TraceSpectrum.norm_character_le` and `TraceSpectrum.character_star` over each fibre. `assemblePrimeBlocks` supplies the family used in `hasSum_extend`. The support identity `primeBlockSupport_union` and product rule `prod_primeBlockSupport` rewrite this sum in terms of rational primes.
