# Fixed tests and local characters in a trace expansion

`SpectrumTest` fixes a twist operator, the infinite and finite test data and integrability proofs for a `TraceSpectrum`. It also assumes the bound of one for the dimensions of the local fixed spaces outside the exceptional set. `coeff` gives the compression traces before adding any corner tests. `extended` adds a finite set of corner tests, and `HasTrace` asserts integrability and the trace class property with the specified twisted trace.

`hasSum` and `hasSum_blocks` give the trace expansion over individual places and over rational primes, respectively. If the coefficient of a summand is nonzero, its fixed spaces away from the exceptional set are lines. `eigenvalue` gives their Hecke algebra characters. For two summands of nonzero coefficient, `eigenvalue_eq_of_blocks` deduces equality of the local algebra characters from equality of block characters under a separation hypothesis on the block maps.

## Origin

The expansion formulas specialize `TraceSpectrum.hasSum_extend` and `TraceSpectrum.hasSum_blocks`. `TraceSpectrum.fixedDim_eq_one_of_weight_ne_zero` detects the lines and `summandCharacter_of_line` identifies the monoid and algebra evaluations. To recover the local characters, write the chosen place as the image of a place in a prime block under `primeBlockEquiv`, apply separation to that block, then evaluate the resulting tuple equality at the chosen place.
