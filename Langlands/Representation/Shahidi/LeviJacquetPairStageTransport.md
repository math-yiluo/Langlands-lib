# Two-block section transports for adjacent swaps

`inducedFamilyEqEquiv` transports normalized induced sections when the inducing families are equal. It applies the normalized product family equivalence to the equality of the twisted families. Substituting the family equality reduces the map to the identity.

`exchangedVector_heq` identifies the permuted section with the section of the exchanged pair after transporting rank, block shape, inducing family, and exponents. The transported compact restrictions agree by `exchangedVector_compactRestriction`. After substituting the rank, shape, family, and parameter equalities, injectivity of compact restriction identifies the sections.

`pairSmoothFamily_eq_twoBlockFactors` compares the bundled pair used in induction in stages with the classification pair by evaluating at both labels. The same argument identifies the family twisted at the two parameters with the pair of the individually twisted factors. The block equivalences into the literal pair agree at each label, so they give the same normalized product map on corresponding sections.

`firstPairStagesFactors_pair_apply` and `lastPairStagesFactors_pair_apply` identify the pair slots of \((AB)C\) and \(A(BC)\) with `twistedPairSourceEquiv`. In each slot the family and shape equivalences in the stage map preserve the heterogeneous equality of the input section. The remaining map is `pairSmoothFamilyProductEquiv` for the two twisted factors, which agrees with the literal twisted pair equivalence.
