# Transport of the two trace sums for a cyclic induction fibre

`CyclicInductionFibreTraceSumsTransportStatement` takes two indexed families
of cuspidal presentations with admissible components at selected finite
places of number fields `K` and `L`. The lower family also carries nonzero
intertwiners for the prescribed determinant character read on the completion.
The coordinate maps apply bicontinuous field isomorphisms entrywise. On the
lower side the map also relabels the indices along a rank equality and
conjugates by a given matrix.

The theorem supplies admissibility of the transported local components and
intertwiners for the lower family on the prescribed field. For every choice of
scalar coefficients, tests and a proposed sum, each trace family has that sum
in the prescribed coordinates exactly when the corresponding trace family
has that sum on the completions. The distributions in the prescribed
coordinates use the pushed-forward Haar measures, while those on the
completions use the pulled-back tests.

This is the termwise coordinate invariance of the local traces used in
Henniart and Herb, *Automorphic Induction for GL(n) (over Local Non-Archimedean
Fields)*, §§8.9–8.10. The proof transports each lower trace by
`cyclicInductionFibreLowerTraceTransport` and each upper trace by
`fibreOrdinaryDistributionTransport`. The upper measure returns to the
original measure upon pushing forward along the inverse coordinate map.
Equality of the individual complex terms then gives both `HasSum`
equivalences.
