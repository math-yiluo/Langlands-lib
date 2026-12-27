# Segment geometry on the bounded packet table

`StarSupportTableStatement` is a criterion for assembling the data of `StarSegmentGeometry` used to control the Jacquet powers in AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, §§7.2–7.6. It uses the row comparisons derived from the derivative and transfer calculations of Appendix C, pp. 166–174.

Cut a local system at the degree of $G$ and take its table for the extension of $G$. Assume the component tempered input and pairings on this cut system. Fix a tensor catalog, packet coordinates and ordinary determinants. Take an embedding of labels into the irreducible Weil basis, table labels, coordinates at each key and tempered label comparisons in every such coordinate system. Assume regular Haar measures for the bounded tempered even orthogonal cases and determinant actions at the bounded tempered keys.

For the Jacquet data over a local field, require a segment realization `SegAttached`, the tower and signs, finite series for each Jacquet functor on irreducibles and agreement of inducing rank with the basis dimension. For each actual family of Jacquet operators assume the following conditions.

* Every shortening in the same family at a present block of length at least two satisfies `StarPrincipalRow.OrbitRow`.
* For each coding and each such block of odd multiplicity, if the power of order that multiplicity vanishes on the occurrence, the family spectrum has an `InitialBounded.Segment` at the block.

Then `StarSegmentGeometry` is inhabited for these Jacquet data, bound, labels and basis. In particular, the shortened keys and recursive Jacquet comparison diagrams need no further hypotheses. The statement leaves the support and transfer data of `OrbitRow` and the odd-power segment condition as inputs.
