# Bounded defect on the two sides of a comparison

For a defect function with `HasDeltaLoci`, `defectAtMost h b` is the open where the defect is at most $b$. Its complement is the closed upper locus of level $b+1$. Given maps from a common scheme to two such bases, `commonDefectOpen` intersects the two inverse images. By `commonDefectOpen_iff`, a map lands in this intersection exactly when the composites land in the respective bounded opens. The two bounds may differ.

`boundedCapRanks` fixes a finite field, a smooth proper geometrically connected projective curve, pinned root data in good characteristic, the twist and Weyl data, a finite étale trivialization and a bound $b$. There is a degree threshold independent of the line bundle, representing base, mark and pointed open. For a line bundle of degree above this threshold with a square root, on any such pointed open the cameral defect has loci. Any comparison domain mapping into its bounded open has `HasGoodCapRanks` for a pairing admitting `HasPicardCapRealization` at each point of the domain's image in the geometric base.

The threshold comes from `pointedGoodEscape`. The resulting good open contains every point of defect at most $b$, so membership there gives the inequality at every deficient level. Transport good characteristic along the root datum equivalence and apply `HasGoodCapRanks.of_picard` with those inequalities. For two sets of data the open intersection above allows each application to use its own estimate. Neither nonemptiness of the intersection nor existence of the realizations is asserted.

This specializes the escape and good open arguments of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§5.7 and 7.8, to the two-sided use of the cap comparison in §8.8.
