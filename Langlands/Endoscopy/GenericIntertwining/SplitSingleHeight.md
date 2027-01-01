# One cut in a split symplectic or odd special orthogonal group

`SplitSingleHeightStatement` supplies the simultaneous height and scalar condition `ArthurNormalization.AdjacentHeightWalls` used in the p-adic regularity argument of `PadicAdjacentRegularity`. The application is to AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, v3, §1.7 (regularity before Proposition 1.7.2) and §A.6 (the common-Levi operators in its proof). This is a derived matrix calculation.

Fix a cut at dimension $i+1$ in the split group of rank $n$, with $0\le i<n$. Take the actual standard Levi $M$, its block determinant valuations `splitBCBlockValuation`, and a subgroup $K$ with `HeightData` for every parabolic in `parabolicsWithLevi` for $M$. The cocharacters are required to lie in the split center and satisfy the signed indicator formula of `ClassicalBlockTwistsStatement` for the level of this flag.

For each ordered adjacent pair there exists a nonzero continuous complex linear functional on the block twist space. Differences in its kernel annihilate the source heights of the target radical in Iwasawa decompositions with respect to $K$. They also annihilate the scalar exponents on both sides of the separating Levi.

The reason one functional suffices is that the labels are $-1,1$ and possibly $0$. The two outer blocks have inverse determinants by preservation of the form, and the middle block, if present, has valuation zero. The signed indicators have the same antisymmetry. Thus the outer parameter difference controls both pairings, even when the ambient parameter space has three coordinates. This provides a wall input only. The analytic conditions on the integrals and normalizing factors are separate.
