# Continuation of the longest intertwining integral

`KPLongIntertwiningContinuationProperties` records meromorphic continuation of the
normalized longest intertwining integral, with one holomorphy domain for all sections
and evaluation points at a given inducing character and exponent. It includes the
height-character identity on the dominant chamber used in the exceptional residue
comparison. [Kazhdan and Patterson, *Metaplectic forms*, §II.1, pp. 110–114](https://www.numdam.org/item/PMIHES_1984__59__35_0/)

`kpLongIntertwiningContinuationProperties_of_continuation` specializes the continuation
of all intertwining integrals to the longest permutation. The theorem
`kpLongIntertwiningContinuationProperties_of_meromorphicContinuation` applies
`kpChamberGlue` to a continuation that agrees with the normalized integral at
sufficiently regular parameters. The resulting family agrees throughout the dominant
chamber with the normalized integral. Its domain of holomorphy is the union of the
given domain and the chamber.
