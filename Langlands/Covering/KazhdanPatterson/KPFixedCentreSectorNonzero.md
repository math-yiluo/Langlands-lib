# Nonzero local traces on the fixed central sector

`HasKPFullProduct` records a tuple of local factors realized by the full function of a central test with prescribed character and measure. This condition is independent of the representation. `HasKPFullProduct.bounded` supplies a bounded realization on every isometric action with continuous orbits under the stated topology and Haar hypotheses. Indeed `kpTraceCutoffAverage_compact` gives an integrable cutoff, so `integratedIsometricAction` applies.

Suppose a factor of a product giving `HasKPSectorWeights` is the central average of a corner test and the tuple replacing this factor by the averaged normalized level satisfies `HasKPFullProduct`. At each summand of nonzero weight, `HasKPSectorWeights.nonzero` gives nonvanishing of the character distribution of any admissible irreducible isotypic model at this place on the original corner test.

The action on the summand preserves norms and has continuous orbits by descent through the split centre. The prescribed central action is trivial on the intersection of the centre with the discrete subgroup. Isotypy gives separation by local occurrences, using equality of the two choices of decidable equality in the single-place inclusion. The bounded realization for the changed tuple thus allows `HasKPTraceValue.distribution_ne_zero` to be applied to the weight.
