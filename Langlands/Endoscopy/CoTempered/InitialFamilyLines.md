# Centered inductions within a classical family

`InitialFamilyLinesStatement` concerns the preceding derivatives and the highest derivative at zero in the initial case of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Lemma 7.2.2(1)–(2), pp. 122–123. It is a conditional reduction to one-step hypotheses for centered segments.

For a starting tempered occurrence $\sigma$, `JacquetTable.familySpectrum` keeps those good tempered occurrences whose groups are in the same family and have the same parity of standard degree as the group of $\sigma$. Induction by a pair preserves both conditions. The ambient irreducible classes and the Jacquet operators remain those of the whole table.

Assume a block trace catalog, presentations at all keys, injectivity of the packet pairing at the good tempered occurrences and compatible `TemperedBlockLabels` there in common Weil coordinates. Then the table satisfies the full derivative criterion and its generator values separate members of each fixed parameter in each of the restricted spectra.

* If `SegmentPairLine` holds in the restricted spectrum for each starting occurrence and each of its blocks of length at least two, the original table satisfies `Previous` and `EvenPreviousAt` at every occurrence. These statements concern the power one below the multiplicity when the full power vanishes.
* Fix a label $b$. At each occurrence containing $(b,1)$ assume `InitialUnitaryStep` in its restricted spectrum. This comprises the unitary commutation rule with coefficient two, restriction and multiplicity at most one for induction by a pair, vanishing below two copies, and the two occurrence bounds for removing a pair. Then `InitialZero` holds on the original table for $b$. It gives a positive ordinary coefficient at the highest power and vanishing at the next power under the reduction and parity conditions of `InitialZero`.

The two one-step hypotheses are independent. Neither requires separation of an empty parameter across different classical families.
