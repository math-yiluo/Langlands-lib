# Open-chamber spherical majorant on the opposite radical

`Langlands.RealReductive.oppositeRadicalXiMajorant R` proves
`OppositeRadicalXiMajorantStatement R`. For each inner-type group and parabolic pair,
the open-chamber spherical weight on the opposite radical has one Haar-integrable
majorant for all left translates by elements of a given compact set.

The Lean proof applies `oppositeRadicalXiMajorantReduction R` to
`oppositeRadicalXiIntegrable R`. The latter supplies integrability of the weight at
the identity translate. The reduction bounds the split-coordinate and Levi
spherical translation factors on compact sets and multiplies the weight at the
identity by a constant that bounds their product.

The source is Borel and Wallach, *Continuous Cohomology, Discrete Subgroups,
and Representations of Reductive Groups*, second edition (2000), Lemma IV.4.2,
printed p. 84.
