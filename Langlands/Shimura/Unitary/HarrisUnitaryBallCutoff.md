# Orbit cutoffs on the Harris negative-line ball

The compact stabilizer of the origin has compact image in the ambient matrix space. Its image is the set of tuples of ordinary unitary matrices whose distinguished matrix commutes with the signature matrix. The embedding into the ambient matrices transfers compactness to the actual norm-one group.

To prove proper discontinuity on the ball, lift two compact sets by the continuous section. A group element moving a point from the first set into the second moves its lift into the product of the second lifted set with the compact stabilizer. The resulting set of elements of a discrete subgroup is finite. Cocompactness in the left quotient of the group supplies a compact set of representatives there. Projecting it to the ball gives a compact set meeting every orbit. Applying the smooth cutoff construction to the fractional matrix coordinates produces the normalized weights.

The averaging argument uses the discrete action on the symmetric space in Borel and Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of Reductive Groups*, second edition, VII.2.2–2.7, printed pp. 139–142 (retained source `borel-wallach-2000-continuous-cohomology-2nd-ed`, SHA-256 `05a054dba5e4c3a8e2098248b2a91cc3b0863af009ffa93806e748ad7a95e142`).

The compactness of the stabilizer in the norm-one group is `isCompact_harrisUnitaryCompact`. [Geometry of the unitary domain](HarrisUnitaryDomainGeometry.md)
