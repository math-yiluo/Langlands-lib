# The coarse pair integral as a composite of adjacent integrals

`firstPastPairCoarseOrderedMap` takes a section of the coarse stage induction for \(A(BC)\) to the ordered induction for \((BC)A\). It reads the coarse source in the ordered product, regroups to \((AB)C\), exchanges \(A,B\), regroups to \(B(AC)\), exchanges \(A,C\), and regroups to \((BC)A\).

`firstPastPairCoarsePairTarget_read_of_integrals` identifies this map with the section obtained from the literal pair exchange at real inner exponents. It assumes admissibility of the inner inductions and inducing factors, irreducibility of the flattened factors, and convergence of the specified intertwining integrals for a common self-dual Haar measure.

The calculation is the length-additive composition of integrals from Shahidi's 1981 Proposition 3.2.1, applied to this refinement by `firstPastPairCoarseFlatIntegral`. Its formula on flattened sections determines the literal pair target by `firstPastPairCoarsePairTarget_read_of_flat`.
