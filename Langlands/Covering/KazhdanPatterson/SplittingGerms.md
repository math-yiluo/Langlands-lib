# Local agreement of splittings in a finite-exponent central extension

Let \(\pi\) have central kernel killed by \(e\). Two elements with the
same projection have equal \(e\)-th powers; this is the Library lemma
`Langlands.pow_eq_of_map_eq_of_central_kernel`, which this file uses
and does not reprove. It follows that two homomorphisms with equal
projection agree on \(e\)-th powers. If the power map sends the identity
neighborhood filter of their domain to itself, they agree on an identity
neighborhood. This makes the equalizer subgroup open. The power-map
property descends to open subgroups by their open embeddings in the
base.

For a splitting on an open subgroup, restrict it and its conjugate to
the intersection where both projections are defined. Apply the
agreement lemma there to obtain `LocalSplitData.ofPowerMapOpenAtOne`.
The same comparison on the intersection for a pair of open splittings
shows that the induced topologies have equal identity neighborhood
filters, hence are equal. The open split image meets the kernel only at
its identity, so the kernel is discrete in the constructed topology.

This is the splitting-germ argument of Kazhdan and Patterson,
*Metaplectic forms*, §0.1, printed p. 43 (PDF p. 10), with the local
power-map property as an explicit hypothesis. The construction starts
with a homomorphic open splitting.
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
