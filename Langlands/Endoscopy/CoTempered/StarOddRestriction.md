# The odd restriction laws before the full table is built

`StarOddRestrictionStatement` is the bounded induction step underlying the
odd predecessor in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical
groups*, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3),
Theorem C.4.4(1) and §7.5.

Start with labels, an injective code and operators on the whole disjoint
union of irreducibles. `starFamilySpectrum` retains the occurrences of one
family and degree parity, keeping the original operators. It agrees with
`JacquetTable.familySpectrum` when a full table is available.

Assume the table separation implication, a trace catalog, presentations,
injective packet pairings at the good tempered occurrences and tempered
coordinates in a common Weil basis. At every vanishing full power of odd
order for a block of length at least two, assume `InitialBounded.Segment`
in the corresponding family. In particular the induction restriction laws
for adding one pair of blocks are needed only when the resulting weight
fits the given bound.

Then `StarTableRestrictions` holds on the original occurrence spectrum.
This gives the predecessor decomposition, a cuspidal derivative and both
restriction laws for the iterated inductions. It requires no full derivative
criterion or packet result at a larger degree.
